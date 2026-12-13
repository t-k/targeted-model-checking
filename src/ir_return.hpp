#pragma once
#include "generated/TmcCore.h"
#include <cstddef>
#include <cstdint>

namespace ir {
// Target only single-threaded paths forked from the same call that return without synchronization.
inline bool canCombine(uint64_t call, uint64_t other, size_t workers, uint64_t before, uint64_t after) {
    return TmcCore_combine(call,other,workers,before,after);
}

// Combine only exits parked in an earlier iteration without popping states waiting on return.
inline bool laterExit(unsigned previous, unsigned current, uint64_t parked) {
    return TmcCore_later(previous,current,parked);
}
} // namespace ir
