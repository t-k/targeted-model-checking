#pragma once
#include "generated/TmcCore.h"

namespace ir {
inline bool canForward(bool sameAddress, unsigned written, unsigned requested,
                       bool storedPointer, bool loadPointer) {
    return TmcCore_forward(sameAddress,written,requested,storedPointer,loadPointer);
}
}
