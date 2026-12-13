#pragma once

namespace ir {
inline bool canForward(bool sameAddress, unsigned written, unsigned requested,
                       bool storedPointer, bool loadPointer) {
    return sameAddress && written==requested && storedPointer==loadPointer;
}
}
