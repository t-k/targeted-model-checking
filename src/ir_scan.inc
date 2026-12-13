// 各位置で分岐せず、そこまで到達する条件だけを読み出しに付ける。
expr Machine::scan(const CallInst &call, StringRef name, const std::vector<expr> &a) {
    bool length = name == "strlen" || name == "strnlen";
    bool search = name == "strchr" || name == "memchr";
    bool pair = !length && !search;
    bool text = name != "memcmp" && name != "memchr";
    bool bounded = !text || name == "strnlen" || name == "strncmp";
    unsigned args = length ? 1 : 2;
    auto arg = [&](unsigned i) { return call.getArgOperand(i)->getType(); };
    need(a.size() == args + unsigned(bounded) && arg(0)->isPointerTy() &&
             (!pair || arg(1)->isPointerTy()) && (!search || arg(1)->isIntegerTy(32)) &&
             (!bounded || arg(args)->isIntegerTy(64)) &&
             (search ? call.getType()->isPointerTy() : call.getType()->isIntegerTy(length ? 64 : 32)),
         "byte scan signature");
    need(!sampling && s.threads.workers.size() == 1, "concurrent or sampled byte scan");
    auto n = bounded ? a[args].simplify() : bv(UINT64_MAX);
    if (name == "memcmp") {
        for (unsigned j = 0; j < 2; ++j)
            check(n == 0 || s.mem.valid(a[j], n, 1, false), "memcmp bounds");
        if (z3::eq(a[0], a[1]))
            return bv(0, 32);
    }
    auto target = search ? resize(a[1], 8).simplify() : bv(0, 8);
    auto result = length ? n : bv(0, search ? 128 : 32);
    // 任意の位置に停止条件またはポインタ表現があり得るかを一度で調べる。
    // 全長が有効と確定しない場合は、途中停止も許す逐次検査に戻す。
    uint64_t count;
    if (bounded && n.is_numeral_u64(count) && count >= 64 && count <= UINT32_MAX &&
        s.mem.valid(a[0], count, 1, false).simplify().is_true() &&
        (!pair || s.mem.valid(a[1], count, 1, false).simplify().is_true())) {
        auto i = expr(ctx, Z3_mk_fresh_const(ctx, "position", ctx.bv_sort(32)));
        auto p = a[0] + resize(i, 128);
        auto q = pair ? a[1] + resize(i, 128) : p;
        auto x = s.mem.read(p, 1), y = pair ? s.mem.read(q, 1) : target;
        auto stop = (pair ? x != y : x == y) || (ctx.bool_val(text) && x == 0);
        auto tagged = s.mem.tag(p) != 0;
        if (pair)
            tagged = tagged || s.mem.tag(q) != 0;
        auto witness = s.guard && z3::ult(i, bv(count, 32)) && (tagged || stop);
        z3::expr_vector assumptions(ctx);
        assumptions.push_back(witness);
        ++queries;
        if (solver.check(assumptions) == z3::unsat)
            return result;
    }
    auto live = ctx.bool_val(true);
    std::vector<std::pair<expr,expr>> choices;
    // Cの比較結果は符号だけが決まる。正負それぞれの全値を残す。
    auto raw = pair ? fresh("comparison", 32) : bv(0, 32);
    auto low = raw | bv(0x80000000, 32);
    auto magnitude = raw & bv(0x7fffffff, 32);
    auto high = z3::ite(magnitude == 0, bv(1, 32), magnitude);
    for (unsigned i = 0; ; ++i) {
        auto within = z3::ult(bv(i), n).simplify();
        if (within.is_false() || live.is_false())
            break;
        auto active = within.is_true() ? live : live && within;
        if (i == 4096) {
            limit(!active, "byte scan budget");
            break;
        }
        // 記号的な長さや終端を持つ場合だけ、倍々の位置で残りの到達性を確かめる。
        if (i >= 16 && (i & (i - 1)) == 0 && !active.is_true() && !possible(s.guard && active))
            break;
        // 直前の1バイトが有効なら次の位置は32ビットのオフセット内に収まる。
        auto p = (a[0] + bv(i, 128)).simplify();
        auto q = pair ? (a[1] + bv(i, 128)).simplify() : p;
        auto valid = s.mem.valid(p, 1, 1, false);
        if (pair)
            valid = (valid && s.mem.valid(q, 1, 1, false)).simplify();
        if (!valid.is_true()) {
            check(!active || valid, "byte scan bounds");
            if (valid.is_false())
                break;
        }
        ++scanBytes;
        auto read = [&](const expr &ptr) {
            return s.mem.load(ptr, 1, false, [&](auto pred, auto why) {
                if (!pred.simplify().is_true())
                    limit(!active || pred, why);
            }, &forwarded);
        };
        auto x = read(p), y = pair ? read(q) : target;
        uint64_t l, r;
        auto stop = x.is_numeral_u64(l) && y.is_numeral_u64(r)
            ? ctx.bool_val(TmcCore_stopByte(pair, text, l, r))
            : ((pair ? x != y : x == y) || (ctx.bool_val(text) && x == 0)).simplify();
        if (stop.is_false())
            continue;
        auto value = length ? bv(i) : p;
        if (search && text)
            value = z3::ite(x == y, p, bv(0, 128));
        if (pair)
            value = z3::ite(x == y, bv(0, 32), z3::ite(z3::ult(x, y), low, high));
        choices.emplace_back(within && stop, value);
        if (stop.is_true())
            break;
        live = live && !stop;
    }
    // 後ろから選択式を作ると、最初の停止位置が最優先になる。
    for (auto it = choices.rbegin(); it != choices.rend(); ++it)
        result = z3::ite(it->first, it->second, result);
    return result.simplify();
}
