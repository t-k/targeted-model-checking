// <ctype.h> functions that are called as such rather than through the tables or macros of a header.
bool Machine::ctypeCall(const CallInst &call, StringRef name, const std::vector<expr> &a) {
    auto *test = ctype::predicate(name);
    // Darwin's header calls the functions with underscores.
    const bool lower = name == "tolower" || name == "__tolower", upper = name == "toupper" || name == "__toupper";
    if (!test && !lower && !upper)
        return false;
    need(a.size() == 1 && width(a[0]) == 32 && call.getType()->isIntegerTy(32), "character function signature");
    const auto &c = a[0];
    // Neither an unsigned char nor EOF: undefined (C11 7.4p1).
    check(c == bv(UINT32_MAX, 32) || z3::ule(c, bv(255, 32)), "character argument out of range");
    if (!test) {
        auto letter = z3::uge(c, bv(lower ? 'A' : 'a', 32)) && z3::ule(c, bv(lower ? 'Z' : 'z', 32));
        bind(&call, z3::ite(letter, lower ? c + 32 : c - 32, c).simplify());
        return true;
    }
    auto member = ctx.bool_val(false);
    for (int from = 0; from < 256; ++from) {
        if (!test(from))
            continue;
        int to = from;
        while (test(to + 1))
            ++to;
        member = member || (z3::uge(c, bv(uint64_t(from), 32)) && z3::ule(c, bv(uint64_t(to), 32)));
        from = to;
    }
    // Only the difference between zero and nonzero is specified.
    const bool truth = llvm::all_of(call.users(), [](const User *user) {
        auto *cmp = dyn_cast<ICmpInst>(user);
        auto *zero = cmp ? dyn_cast<ConstantInt>(cmp->getOperand(1)) : nullptr;
        return zero && zero->isZero() && cmp->isEquality();
    });
    auto positive = bv(1, 32);
    if (!truth) {
        auto any = fresh("ctype", 32);
        positive = z3::ite(any == 0, positive, any);
    }
    bind(&call, z3::ite(member, positive, bv(0, 32)).simplify());
    return true;
}

// C standard library string, aligned-allocation, arithmetic, and termination functions.
bool Machine::stdlibCall(const CallInst &call, StringRef name, const std::vector<expr> &a) {
    auto ret = [&](const expr &e) {
        need(width(e) == bits(call.getType()), "return width");
        bind(&call, e);
    };
    // Safely compute string length up to the NUL terminator or limit (checking read bounds and pointer tags).
    auto stringLen = [&](const expr &p, const expr &limitVal) -> expr {
        checkReadable(p);
        bool concurrent = s.threads.workers.size() > 1;
        auto lim = resize(limitVal, 64).simplify();
        auto result = lim;
        auto live = ctx.bool_val(true);
        for (uint64_t i = 0; i < 256; ++i) {
            auto active = (live && z3::ult(bv(i, 64), lim)).simplify();
            if (!possible(s.guard && active))
                break;
            auto cur = z3::concat(p.extract(127, 32), (p.extract(31, 0) + bv(i, 32)).simplify()).simplify();
            check(!active || s.mem.valid(cur, 1, 1, false), "string read out of bounds");
            auto b = s.mem.load(cur, 1, false, [&](auto cond, auto why) { limit(!active || cond, why); });
            auto isNul = (b == 0).simplify();
            result = z3::ite(active && isNul, bv(i, 64), result).simplify();
            live = (live && !isNul).simplify();
            if (!possible(s.guard && live))
                break;
        }
        need(!possible(s.guard && live && z3::ult(bv(256, 64), lim)), "string length budget");
        auto res = result.simplify();
        if (concurrent) {
            auto readLen = z3::ite(z3::ult(res, lim), res + bv(1, 64), lim).simplify();
            access(p, readLen, true, false, false);
        }
        return res;
    };
    auto checkNoOverlap = [&](const expr &p1, const expr &n1, const expr &p2, const expr &n2) {
        auto same = p1.extract(63, 32) == p2.extract(63, 32);
        auto a1 = resize(p1.extract(31, 0), 64), a2 = resize(p2.extract(31, 0), 64);
        auto separate = z3::ule(a1 + n1, a2) || z3::ule(a2 + n2, a1);
        check(!same || n1 == 0 || n2 == 0 || separate, "overlapping string copy");
    };

    if (name == "strcpy" || name == "stpcpy" || name == "__strcpy_chk" || name == "__stpcpy_chk") {
        bool fortified = name.ends_with("_chk");
        bool returnsEnd = name == "stpcpy" || name == "__stpcpy_chk";
        need(a.size() == (fortified ? 3u : 2u) && width(a[0]) == 128 && width(a[1]) == 128 &&
             (!fortified || width(a[2]) <= 64), "strcpy signature");
        auto len = stringLen(a[1], bv(UINT64_MAX, 64));
        auto total = (len + bv(1, 64)).simplify();
        if (fortified)
            check(z3::ule(total, resize(a[2], 64)), "strcpy destination bounds");
        check(s.mem.valid(a[0], total, 1, true), "strcpy destination bounds");
        checkAssigns(a[0], total);
        checkNoOverlap(a[0], total, a[1], total);
        if (s.threads.workers.size() > 1)
            access(a[0], total, false, true, false);
        transferMem(a[0], a[1], total, false);
        if (returnsEnd) {
            auto end = z3::concat(a[0].extract(127, 32),
                                  (a[0].extract(31, 0) + resize(len, 32)).simplify()).simplify();
            ret(end);
        } else {
            ret(a[0]);
        }
        return true;
    }
    if (name == "strncpy" || name == "__strncpy_chk") {
        bool fortified = name.ends_with("_chk");
        need(a.size() == (fortified ? 4u : 3u) && width(a[0]) == 128 && width(a[1]) == 128 &&
             width(a[2]) <= 64 && (!fortified || width(a[3]) <= 64), "strncpy signature");
        auto n = resize(a[2], 64).simplify();
        auto len = stringLen(a[1], n);
        auto copyLen = z3::ite(z3::ult(len, n), len + bv(1, 64), n).simplify();
        if (fortified)
            check(z3::ule(n, resize(a[3], 64)), "strncpy destination bounds");
        check(n == 0 || s.mem.valid(a[0], n, 1, true), "strncpy destination bounds");
        checkAssigns(a[0], n);
        checkNoOverlap(a[0], n, a[1], copyLen);
        if (s.threads.workers.size() > 1)
            access(a[0], n, false, true, false);
        transferMem(a[0], a[1], copyLen, false);
        auto rem = (n - copyLen).simplify();
        auto tailPtr = z3::concat(a[0].extract(127, 32),
                                  (a[0].extract(31, 0) + resize(copyLen, 32)).simplify()).simplify();
        transferMem(tailPtr, bv(0, 8), rem, true);
        ret(a[0]);
        return true;
    }
    if (name == "strcat" || name == "strncat" || name == "__strcat_chk" || name == "__strncat_chk") {
        bool fortified = name.ends_with("_chk");
        bool bounded = name == "strncat" || name == "__strncat_chk";
        unsigned expected = 2u + unsigned(bounded) + unsigned(fortified);
        need(a.size() == expected && width(a[0]) == 128 && width(a[1]) == 128 &&
             (!bounded || width(a[2]) <= 64) && (!fortified || width(a.back()) <= 64), "strcat signature");
        auto dlen = stringLen(a[0], bv(UINT64_MAX, 64));
        auto slen = stringLen(a[1], bounded ? resize(a[2], 64) : bv(UINT64_MAX, 64));
        auto dstEnd = z3::concat(a[0].extract(127, 32),
                                 (a[0].extract(31, 0) + resize(dlen, 32)).simplify()).simplify();
        auto writeLen = (slen + bv(1, 64)).simplify();
        auto totalLen = (dlen + writeLen).simplify();
        if (fortified)
            check(z3::ule(totalLen, resize(a.back(), 64)), "strcat destination bounds");
        check(s.mem.valid(dstEnd, writeLen, 1, true), "strcat destination bounds");
        checkAssigns(dstEnd, writeLen);
        auto srcRead = bounded
            ? z3::ite(z3::ult(slen, resize(a[2], 64)), (slen + bv(1, 64)).simplify(), resize(a[2], 64)).simplify()
            : writeLen;
        checkNoOverlap(a[0], totalLen, a[1], srcRead);
        if (s.threads.workers.size() > 1)
            access(dstEnd, writeLen, false, true, false);
        transferMem(dstEnd, a[1], slen, false);
        auto nulPos = z3::concat(a[0].extract(127, 32),
                                 (a[0].extract(31, 0) + resize(dlen + slen, 32)).simplify()).simplify();
        writeMem(nulPos, bv(0, 8), false);
        ret(a[0]);
        return true;
    }
    if (name == "strrchr") {
        need(a.size() == 2 && width(a[0]) == 128 && width(a[1]) <= 64, "strrchr signature");
        bool concurrent = s.threads.workers.size() > 1;
        auto target = resize(a[1], 8).simplify();
        auto found = bv(0, 128);
        auto readCount = bv(0, 64);
        auto live = ctx.bool_val(true);
        for (uint64_t i = 0; i < 256; ++i) {
            if (!possible(s.guard && live))
                break;
            auto cur = z3::concat(a[0].extract(127, 32), (a[0].extract(31, 0) + bv(i, 32)).simplify()).simplify();
            check(!live || s.mem.valid(cur, 1, 1, false), "strrchr read out of bounds");
            auto b = s.mem.load(cur, 1, false, [&](auto cond, auto why) { limit(!live || cond, why); });
            readCount = z3::ite(live, bv(i + 1, 64), readCount).simplify();
            found = z3::ite(live && b == target, cur, found).simplify();
            live = (live && b != 0).simplify();
        }
        need(!possible(s.guard && live), "strrchr length budget");
        if (concurrent)
            access(a[0], readCount, true, false, false);
        ret(found);
        return true;
    }
    if (name == "strdup" || name == "strndup") {
        bool bounded = name == "strndup";
        need(a.size() == (bounded ? 2u : 1u) && width(a[0]) == 128 &&
             (!bounded || width(a[1]) <= 64), "strdup signature");
        auto len = stringLen(a[0], bounded ? resize(a[1], 64) : bv(UINT64_MAX, 64));
        auto allocSize = (len + bv(1, 64)).simplify();
        limit(z3::ule(allocSize, bv(UINT32_MAX, 64)), "allocation exceeds object model");
        auto p = s.mem.allocate(resize(allocSize, 128), Storage::Heap, 16, false);
        auto ok = fresh("allocation", 1) != 0;
        s.mem.object(p).live = ok;
        transferMem(p, a[0], len, false);
        auto nulPos = z3::concat(p.extract(127, 32), resize(len, 32)).simplify();
        writeMem(nulPos, bv(0, 8), false);
        ret(z3::ite(ok, p, bv(0, 128)));
        return true;
    }
    if (name == "aligned_alloc") {
        need(a.size() == 2 && width(a[0]) <= 64 && width(a[1]) <= 64 && call.getType()->isPointerTy(),
             "aligned_alloc signature");
        auto alignVal = concrete(resize(a[0], 64));
        need(alignVal <= 4096, "large aligned_alloc alignment");
        if (alignVal == 0 || (alignVal & (alignVal - 1)) != 0) {
            ret(bv(0, 128));
            return true;
        }
        auto n = resize(a[1], 128);
        limit(z3::ule(n, bv(UINT32_MAX, 128)), "allocation exceeds object model");
        auto p = s.mem.allocate(n, Storage::Heap, unsigned(alignVal), false);
        auto ok = fresh("allocation", 1) != 0;
        s.mem.object(p).live = ok;
        ret(z3::ite(ok, p, bv(0, 128)));
        return true;
    }
    if (name == "posix_memalign") {
        need(a.size() == 3 && width(a[0]) == 128 && width(a[1]) <= 64 && width(a[2]) <= 64 &&
             call.getType()->isIntegerTy(32), "posix_memalign signature");
        auto alignVal = concrete(resize(a[1], 64));
        need(alignVal <= 4096, "large posix_memalign alignment");
        if (alignVal < 8 || (alignVal & (alignVal - 1)) != 0) {
            ret(bv(22, 32)); // EINVAL
            return true;
        }
        check(s.mem.valid(a[0], 8, 8, true), "posix_memalign output pointer");
        auto n = resize(a[2], 128);
        limit(z3::ule(n, bv(UINT32_MAX, 128)), "allocation exceeds object model");
        // Leave the output pointer untouched on failure and write only on success (safe even if output is uninitialized).
        // Separate guards with an exclusive choice variable so return-value merging does not collapse both paths.
        need(pending.size() < maxPaths, "path budget");
        auto okAlloc = fresh("memalign", 1) != 0;
        State failState = s;
        failState.guard = (failState.guard && !okAlloc).simplify();
        failState.frames.back().values.insert_or_assign(&call, bv(12, 32));
        pending.push_back(std::move(failState));
        s.guard = (s.guard && okAlloc).simplify();
        auto p = s.mem.allocate(n, Storage::Heap, unsigned(alignVal), false);
        if (s.threads.workers.size() > 1)
            access(a[0], 8, false, true, false);
        checkAssigns(a[0], bv(8, 64));
        writeMem(a[0], p, true);
        ret(bv(0, 32));
        return true;
    }
    if (name == "abs" || name == "labs" || name == "llabs" || name == "imaxabs") {
        need(a.size() == 1 && call.getType()->isIntegerTy(), "abs signature");
        unsigned w = width(a[0]);
        auto minVal = z3::shl(bv(1, w), bv(w - 1, w));
        check(a[0] != minVal, "signed abs overflow");
        ret(z3::ite(z3::slt(a[0], bv(0, w)), -a[0], a[0]).simplify());
        return true;
    }
    if (name == "abort") {
        check(ctx.bool_val(false), "abort");
        return true;
    }
    if (name == "snprintf" || name == "__snprintf_chk" || name == "sprintf" || name == "__sprintf_chk" ||
        name == "vsnprintf" || name == "__vsnprintf_chk" || name == "vsprintf" || name == "__vsprintf_chk") {
        bool bounded = name.contains("snprintf");
        bool fortified = name.ends_with("_chk");
        bool fromList = name.contains("vs");
        unsigned fmtIdx = 1u + unsigned(bounded) + (fortified ? 2u : 0u);
        need((fromList ? a.size() == fmtIdx + 2 : a.size() > fmtIdx) && width(a[0]) == 128 && width(a[fmtIdx]) == 128,
             "snprintf signature");
        uint64_t bufSize = bounded ? concrete(resize(a[1], 64)) : UINT64_MAX;
        if (fortified) {
            unsigned objIdx = bounded ? 3u : 2u;
            uint64_t objSize = concrete(resize(a[objIdx], 64));
            if (bounded)
                check(ctx.bool_val(bufSize <= objSize), "snprintf destination bounds");
            else
                bufSize = objSize;
        }
        // Read concrete format string (fail-closed if not NUL-terminated within 4096 bytes).
        checkReadable(a[fmtIdx]);
        std::string fmt;
        bool terminated = false;
        for (uint64_t i = 0; i < 4096; ++i) {
            auto cp = z3::concat(a[fmtIdx].extract(127, 32),
                                 (a[fmtIdx].extract(31, 0) + bv(i, 32)).simplify()).simplify();
            check(s.mem.valid(cp, 1, 1, false), "format string out of bounds");
            uint64_t ch = concrete(s.mem.read(cp, 1));
            if (ch == 0) {
                terminated = true;
                break;
            }
            fmt.push_back(static_cast<char>(ch));
        }
        need(terminated, "format string exceeds limit");
        if (s.threads.workers.size() > 1)
            access(a[fmtIdx], fmt.size() + 1, true, false, false);
        std::vector<expr> outBytes;
        std::vector<std::pair<expr, uint64_t>> strArgs;
        unsigned argPos = fmtIdx + 1;
        // Take format arguments either from the call itself or from the argument area behind a va_list.
        struct FormatArg {
            expr value;
            unsigned kind, width; // Kinds match State::varargTypes: 0 integer, 1 floating point, 2 pointer.
        };
        std::optional<expr> cursor;
        if (fromList) {
            const auto &list = a[argPos];
            need(width(list) == 128, "va_list signature");
            if (vaList.aggregate) {
                // SysV passes the caller's own list, which the callee consumes; AAPCS64 passes a copy.
                checkVaList(list, true, true);
                cursor = vaCursor(list);
            } else {
                cursor = list;
            }
            check(s.mem.valid(*cursor, 0, 1, false), "invalid va_list");
            need(cursor->extract(63, 0).simplify().is_numeral(), "symbolic va_list");
            need(inVarargArea(*cursor).is_true(), "unknown va_list origin");
        }
        auto nextArg = [&]() -> FormatArg {
            if (!cursor) {
                check(ctx.bool_val(argPos < a.size()), "format argument mismatch");
                unsigned idx = argPos++;
                auto *ty = call.getArgOperand(idx)->getType();
                unsigned kind = ty->isPointerTy() ? 2u : ty->isFloatingPointTy() ? 1u : ty->isIntegerTy() ? 0u : 3u;
                return {a[idx], kind, bits(ty)};
            }
            uint64_t at = concrete(cursor->extract(63, 0));
            const auto &types = s.varargTypes.at(at >> 32);
            uint64_t slot = (at & UINT32_MAX) / 8;
            check(ctx.bool_val(slot < types.size()), "format argument mismatch");
            need(types[slot].certain, "variadic argument that is either a scalar or an aggregate");
            const unsigned kind = std::min<unsigned>(types[slot].kind, varargs::Aggregate), w = types[slot].width;
            check(s.mem.valid(*cursor, 8, 8, false), "va_arg out of bounds");
            if (s.threads.workers.size() > 1)
                access(*cursor, 8, true, false, false);
            // Scalar slots are zero-extended to eight bytes at the call site.
            auto value = s.mem.load(*cursor, 8, kind == 2u, [&](auto cond, auto why) { limit(cond, why); });
            cursor = offsetPointer(*cursor, 8);
            return {kind < 2u ? resize(value, w) : value, kind, w};
        };
        auto pushStr = [&](const std::string &str) {
            for (unsigned char c : str)
                outBytes.push_back(bv(c, 8));
        };
        // At most one address of unknown length; everything before it is in `outBytes`, everything after it follows.
        struct Address {
            expr value;
            format::Spec spec;
            size_t at;
        };
        std::optional<Address> address;
        auto intArg = [&](const char *what) {
            auto arg = nextArg();
            check(ctx.bool_val(arg.kind == 0u && arg.width == 32), "format field type mismatch");
            uint64_t v = 0;
            need(resize(arg.value, 32).simplify().is_numeral_u64(v), what);
            return static_cast<int>(static_cast<uint32_t>(v));
        };
        const auto blank = bv(' ', 8);
        auto emit = [&](const format::Spec &spec, std::vector<expr> item) {
            for (auto &byte : format::pad(spec, std::move(item), blank))
                outBytes.push_back(byte);
        };
        for (size_t i = 0; i < fmt.size();) {
            if (fmt[i] != '%') {
                outBytes.push_back(bv(static_cast<unsigned char>(fmt[i++]), 8));
                continue;
            }
            need(i + 1 < fmt.size(), "incomplete format specifier");
            if (fmt[i + 1] == '%') {
                outBytes.push_back(bv('%', 8));
                i += 2;
                continue;
            }
            auto parsed = format::parse(fmt, i);
            if (!parsed)
                throw std::domain_error("unsupported format specifier: " + format::quote(fmt, i));
            auto &spec = *parsed;
            if (spec.widthArgument)
                need(spec.setWidth(intArg("symbolic width in snprintf")), "format field exceeds limit");
            if (spec.precisionArgument)
                need(spec.setPrecision(intArg("symbolic precision in snprintf")), "format field exceeds limit");
            auto [val, argKind, argWidth] = nextArg();
            if (spec.conversion == 'c') {
                check(ctx.bool_val(argKind == 0u && argWidth <= 32), "format %c type mismatch");
                emit(spec, {resize(val, 8)});
            } else if (spec.conversion == 's') {
                check(ctx.bool_val(argKind == 2u), "format %s type mismatch");
                checkReadable(val);
                // With a precision, the argument need not be terminated within that many characters.
                const uint64_t most = spec.precision ? static_cast<uint64_t>(*spec.precision) : UINT64_MAX;
                if (!most)
                    check(s.mem.valid(val, 0, 1, false), "string read out of bounds");
                uint64_t n = concrete(stringLen(val, bv(most, 64)));
                strArgs.emplace_back(val, std::min(n + 1, most));
                std::vector<expr> item;
                for (uint64_t k = 0; k < n; ++k) {
                    auto sp = z3::concat(val.extract(127, 32),
                                         (val.extract(31, 0) + bv(k, 32)).simplify()).simplify();
                    item.push_back(s.mem.read(sp, 1));
                }
                emit(spec, std::move(item));
            } else if (spec.integral()) {
                uint64_t v = 0;
                const unsigned w = spec.argumentWidth();
                check(ctx.bool_val(argKind == 0u && argWidth == w), "format integer type mismatch");
                need(resize(val, w).simplify().is_numeral_u64(v), "symbolic integer in snprintf");
                pushStr(format::integer(spec, v));
            } else if (spec.floating()) {
                uint64_t v = 0;
                check(ctx.bool_val(argKind == 1u && argWidth == 64), "format floating-point type mismatch");
                need(val.simplify().is_numeral_u64(v), "symbolic floating-point value in snprintf");
                double number;
                std::memcpy(&number, &v, sizeof number);
                // Libraries differ in how they print NaN and pad infinities.
                need(std::isfinite(number), "infinity or NaN in snprintf");
                pushStr(format::floating(spec, number));
            } else {
                need(spec.conversion == 'p', "unsupported format specifier");
                check(ctx.bool_val(argKind == 2u), "format %p type mismatch");
                auto target = call.getModule()->getTargetTriple();
                need(target.isOSDarwin() || target.isGNUEnvironment(), "format specifier %p on this target");
                auto isNull = (val == 0).simplify();
                need(isNull.is_true() || !possible(s.guard && isNull), "possibly null pointer in snprintf");
                if (isNull.is_true()) {
                    std::vector<expr> item;
                    for (char c : string(target.isOSDarwin() ? "0x0" : "(nil)"))
                        item.push_back(bv(static_cast<unsigned char>(c), 8));
                    emit(spec, std::move(item));
                } else {
                    need(!address && s.threads.workers.size() == 1, "several addresses in snprintf");
                    address = {s.mem.ptrToInt(val, [&](auto cond, auto why) { limit(cond, why); }).simplify(), spec, outBytes.size()};
                }
            }
        }
        // Write the text, end the argument list, and return the length.
        auto store = [&] {
        uint64_t totalLen = outBytes.size();
        uint64_t writeLen = !bounded ? (totalLen + 1)
                                     : (bufSize > 0 ? std::min<uint64_t>(totalLen, bufSize - 1) + 1 : 0);
        if (writeLen > 0) {
            checkNoOverlap(a[0], bv(writeLen, 64), a[fmtIdx], bv(fmt.size() + 1, 64));
            for (const auto &[sp, slen] : strArgs)
                checkNoOverlap(a[0], bv(writeLen, 64), sp, bv(slen, 64));
        }
        if (!bounded) {
            check(s.mem.valid(a[0], totalLen + 1, 1, true), "sprintf destination bounds");
            if (fortified)
                check(ctx.bool_val(totalLen + 1 <= bufSize), "sprintf destination bounds");
            checkAssigns(a[0], bv(totalLen + 1, 64));
            if (s.threads.workers.size() > 1)
                access(a[0], totalLen + 1, false, true, false);
            for (uint64_t k = 0; k < totalLen; ++k) {
                auto dp = z3::concat(a[0].extract(127, 32),
                                     (a[0].extract(31, 0) + bv(k, 32)).simplify()).simplify();
                writeMem(dp, outBytes[k], false);
            }
            auto nul = z3::concat(a[0].extract(127, 32),
                                  (a[0].extract(31, 0) + bv(totalLen, 32)).simplify()).simplify();
            writeMem(nul, bv(0, 8), false);
        } else if (bufSize > 0) {
            uint64_t toWrite = std::min<uint64_t>(totalLen, bufSize - 1);
            check(s.mem.valid(a[0], toWrite + 1, 1, true), "snprintf destination bounds");
            checkAssigns(a[0], bv(toWrite + 1, 64));
            if (s.threads.workers.size() > 1)
                access(a[0], toWrite + 1, false, true, false);
            for (uint64_t k = 0; k < toWrite; ++k) {
                auto dp = z3::concat(a[0].extract(127, 32),
                                     (a[0].extract(31, 0) + bv(k, 32)).simplify()).simplify();
                writeMem(dp, outBytes[k], false);
            }
            auto nul = z3::concat(a[0].extract(127, 32),
                                  (a[0].extract(31, 0) + bv(toWrite, 32)).simplify()).simplify();
            writeMem(nul, bv(0, 8), false);
        }
        // The passed list is indeterminate once a v*printf function has consumed it (C11 7.21.6).
        // Under AAPCS64 this is a by-value copy, so reuse of the caller's original goes undetected.
        if (fromList && vaList.aggregate)
            endVaList(a[fmtIdx + 1]);
        ret(bv(totalLen, 32));
        };
        if (!address) {
            store();
            return true;
        }
        // One path per possible number of digits, so that the length stays concrete.
        const auto prefix = outBytes;
        const auto value = address->value;
        std::optional<State> first;
        for (unsigned digits = 1; digits <= 16; ++digits) {
            auto fits = digits == 16 ? ctx.bool_val(true) : z3::ult(value, bv(uint64_t(1) << (4 * digits), 64));
            auto needed = digits == 1 ? value != 0 : z3::uge(value, bv(uint64_t(1) << (4 * (digits - 1)), 64));
            forkPath(first, fits && needed, [&] {
                std::vector<expr> item{bv('0', 8), bv('x', 8)};
                for (unsigned d = digits; d-- > 0;) {
                    auto nibble = resize(value.extract(4 * d + 3, 4 * d), 8);
                    item.push_back(z3::ite(z3::ult(nibble, bv(10, 8)), nibble + bv('0', 8), nibble + bv('a' - 10, 8)).simplify());
                }
                outBytes = prefix;
                item = format::pad(address->spec, std::move(item), blank);
                outBytes.insert(outBytes.begin() + static_cast<std::ptrdiff_t>(address->at), item.begin(), item.end());
                store();
            });
        }
        resume(first);
        return true;
    }
    if (name == "exit" || name == "_Exit") {
        s.exited = true;
        s.frames.clear();
        return true;
    }
    return false;
}
