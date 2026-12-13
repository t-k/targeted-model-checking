#pragma once
#include "generated/TmcCore.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <tuple>

namespace ir {
// 各成分は、そのスレッドから同期によって観測した最後の時刻。
// 逐次一貫なアトミック変数でも、異なる変数間には無条件で順序を付けない。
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
                bool read, bool write, bool atomic) {
        if (!size)
            return true;
        auto end = start + size;
        auto region = std::make_pair(start,end);
        if (atomic && read && released.count(region))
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
            if (atomic)
                released[region] = now;
        }
        return true;
    }
};
} // namespace ir
