#include "grid.hpp"
#include <cassert>
#include <initializer_list>

int main() {
    constexpr auto limit = uint64_t(PTRDIFF_MAX) / 4;
    assert(!native::fitsArray(1, 0));
    for (auto extent : {1u, 2u, 3u, UINT32_MAX}) {
        assert(native::fitsArray(limit / extent, extent));
        assert(!native::fitsArray(limit / extent + 1, extent));
        assert(!native::fitsArray(UINT64_MAX, extent));
    }
}
