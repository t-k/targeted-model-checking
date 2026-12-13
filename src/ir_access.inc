// Resolve the release source actually read before updating values or clocks.
// Keep the current instruction on the mismatch branch to resume with the same schedule.
void Machine::acquireAt(const expr &p, uint64_t size) {
    auto &t = s.threads;
    if (t.workers.size() == 1 || (t.releases.empty() && t.races.released.empty()))
        return;
    auto start = resize(p, 64).simplify();
    bool fixed = start.is_numeral();
    if (fixed && t.releases.empty())
        return;
    auto &clock = t.workers[t.active].clock;
    auto end = start + bv(size);
    auto take = [&](const expr &condition, const Clock &published) {
        bool changes = false;
        for (unsigned i = 0; i < t.workers.size(); ++i)
            if (TmcCore_advances(clock.stamps[i], published.stamps[i])) {
                changes = true;
                break;
            }
        if (!changes)
            return false;
        auto match = condition.simplify();
        if (match.is_false())
            return false;
        if (!match.is_true()) {
            auto hit = (s.guard && match).simplify();
            if (!possible(hit))
                return false;
            auto miss = (s.guard && !match).simplify();
            if (possible(miss)) {
                need(pending.size() < maxPaths, "path budget");
                pending.push_back(s);
                pending.back().guard = miss;
                pending.back().frames.back().pc = current;
                ++acquireSplits;
            }
            s.guard = hit;
        }
        clock.acquire(published);
        return true;
    };
    // Concrete intervals are handled by Races::access; at most one release is active per input.
    if (!fixed)
        for (auto &[region,published] : t.races.released)
            if (take(start == bv(region.first) && end == bv(region.second), published))
                return;
    for (const auto &r : t.releases)
        if (take(r.live && start == r.start && end == r.end, r.clock))
            return;
}

// Fold concrete accesses into the existing history; keep symbolic ranges without splitting paths by length.
void Machine::access(const expr &p, const expr &size, bool read, bool write, bool atomic,
                     bool doAcquire, bool doRelease, const Clock *releaseClock) {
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
        // Atomic reads acquire published clocks before checking against symbolic history.
        if (atomic && read && !doAcquire && races.released.count({at, at + count})) {
            auto &w = t.workers[t.active];
            if (!w.pendingAcquire)
                w.pendingAcquire = races.released.at({at, at + count});
            else
                w.pendingAcquire->acquire(races.released.at({at, at + count}));
        }
        check(ctx.bool_val(races.access(clock, t.active, at, count, read, write, atomic,
                                        doAcquire, doRelease, releaseClock)), "data race");
        if (t.ranges.empty())
            return;
    }
    auto end = (start + n).simplify();
    // An empty range does not overlap even if contained within another range.
    auto overlap = [&](const expr &lo, const expr &hi) {
        return n != 0 && lo != hi && z3::ult(start, hi) && z3::ult(lo, end);
    };
    auto unordered = [&](unsigned worker, unsigned stamp, bool writing, bool otherAtomic) {
        return TmcCore_unordered(worker == t.active, write, writing, atomic, otherAtomic,
                                 stamp, clock.stamps[worker]);
    };
    for (const auto &prior : t.ranges)
        if (unordered(prior.worker, prior.stamp, prior.write, prior.atomic))
            check(!overlap(prior.start, prior.end), "data race");
    if (!fixed) {
        for (auto &[entry,stamp] : races.history) {
            auto [lo,hi,worker,writing,otherAtomic] = entry;
            if (unordered(worker, stamp, writing, otherAtomic))
                check(!overlap(bv(lo), bv(hi)), "data race");
        }
        t.ranges.push_back({start, end, t.active, ++clock.stamps[t.active], write, atomic});
    }
    if (!write)
        return;
    // Retain prior releases only for inputs that overlap no byte of the new write.
    for (auto &r : t.releases)
        r.live = (r.live && !overlap(r.start, r.end)).simplify();
    t.releases.erase(std::remove_if(t.releases.begin(), t.releases.end(),
                     [](const auto &r) { return r.live.is_false(); }), t.releases.end());
    if (fixed)
        return;
    // Even for concrete released ranges, move them to conditional history once liveness becomes symbolic.
    for (auto it = races.released.begin(); it != races.released.end();) {
        auto lo = bv(it->first.first), hi = bv(it->first.second);
        auto live = (!overlap(lo, hi)).simplify();
        if (live.is_true()) {
            ++it;
            continue;
        }
        if (!live.is_false())
            t.releases.push_back({lo, hi, live, it->second});
        it = races.released.erase(it);
    }
    if (atomic && doRelease)
        t.releases.push_back({start, end, ctx.bool_val(true), releaseClock ? *releaseClock : clock});
}
