#pragma once
#include "generated/TmcCore.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <tuple>

namespace ir {
// Each entry is the latest timestamp observed from that thread via synchronization.
// Even for sequentially consistent atomics, do not unconditionally order distinct variables.
struct Clock {
    static constexpr unsigned capacity = 32;
    std::array<unsigned,capacity> stamps{};
    void acquire(const Clock &other) {
        for (unsigned i=0;i<capacity;++i)
            stamps[i] = std::max(stamps[i],other.stamps[i]);
    }
};

inline bool conflicts(uint64_t start, uint64_t end, bool write, bool atomic, unsigned thread,
                      uint64_t lo, uint64_t hi, bool writing, bool indivisible, unsigned worker,
                      unsigned time, unsigned observed) {
    return TmcCore_unordered(worker == thread, write, writing, atomic, indivisible, time, observed) &&
           lo < end && start < hi;
}

struct Races {
    using Access = std::tuple<uint64_t,uint64_t,unsigned,bool,bool>;
    std::map<Access,unsigned> history;
    std::map<std::pair<uint64_t,uint64_t>,Clock> released;

    bool access(Clock &now, unsigned thread, uint64_t start, uint64_t size,
                bool read, bool write, bool atomic,
                bool doAcquire = true, bool doRelease = true,
                const Clock *releaseClock = nullptr) {
        if (!size)
            return true;
        auto end = start + size;
        auto region = std::make_pair(start,end);
        if (atomic && read && doAcquire && released.count(region))
            now.acquire(released.at(region));
        for (auto &[access,time] : history) {
            auto [lo,hi,worker,writing,indivisible] = access;
            if (conflicts(start,end,write,atomic,thread,lo,hi,writing,indivisible,worker,
                          time,now.stamps[worker]))
                return false;
        }
        history[{start,end,thread,write,atomic}] = ++now.stamps[thread];
        if (write) {
            for (auto it=released.begin();it!=released.end();) {
                if (it->first.first < end && start < it->first.second)
                    it = released.erase(it);
                else
                    ++it;
            }
            if (atomic && doRelease)
                released[region] = releaseClock ? *releaseClock : now;
        }
        return true;
    }
};
} // namespace ir
