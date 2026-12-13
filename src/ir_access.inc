// 具体値は既存の履歴にまとめる。記号的な区間は長さごとの経路に分けずに保持する。
void Machine::access(const expr &p, const expr &size, bool read, bool write, bool atomic) {
    auto &t = s.threads;
    if (t.workers.size() == 1)
        return;
    auto start = resize(p, 64).simplify();
    auto n = resize(size, 64).simplify();
    uint64_t at, count;
    if (n.is_numeral_u64(count) && !count)
        return;
    bool fixed = n.is_numeral_u64(count) && start.is_numeral_u64(at);
    auto &clock = t.workers[t.active].clock;
    auto &races = t.races;
    need(races.history.size() + t.ranges.size() < 16384, "access history budget");
    if (fixed) {
        // アトミック読取りは公開された時計を取り込んでから記号的な履歴と照合する。
        check(ctx.bool_val(races.access(clock, t.active, at, count, read, write, atomic)), "data race");
        if (t.ranges.empty())
            return;
    } else {
        need(!atomic, "symbolic atomic address");
    }
    auto end = (start + n).simplify();
    // 空区間は他の区間の内部にあっても重ならない。
    auto overlap = [&](const expr &lo, const expr &hi) {
        return n != 0 && lo != hi && z3::ult(start, hi) && z3::ult(lo, end);
    };
    auto unordered = [&](unsigned worker, unsigned stamp, bool writing, bool otherAtomic) {
        return TmcCore_unordered(worker == t.active, write, writing, atomic, otherAtomic,
                                 stamp, clock.stamps[worker]);
    };
    for (const auto &prior : t.ranges)
        if (unordered(prior.worker, prior.stamp, prior.write, false))
            check(!overlap(prior.start, prior.end), "data race");
    if (fixed)
        return;
    for (auto &[entry,stamp] : races.history) {
        auto [lo,hi,worker,writing,otherAtomic] = entry;
        if (unordered(worker, stamp, writing, otherAtomic))
            check(!overlap(bv(lo), bv(hi)), "data race");
    }
    if (write) {
        // 非アトミック書込みで上書きされた公開時計を同期に使わせない。
        for (auto it = races.released.begin(); it != races.released.end();) {
            auto hit = overlap(bv(it->first.first), bv(it->first.second));
            if (!possible(s.guard && hit)) {
                ++it;
                continue;
            }
            limit(hit, "conditional atomic release overwrite");
            it = races.released.erase(it);
        }
    }
    t.ranges.push_back({start, end, t.active, ++clock.stamps[t.active], write});
}
