#include "array.hpp"
#include <cassert>
#include <initializer_list>

int main() {
    for (uint32_t step : {3u, 1u, 2u, 4u, 6u, 7u, UINT32_MAX, UINT32_MAX - 1, 0x80000000u}) {
        auto inv = native::inverse(step);
        for (uint32_t k : {0u, 1u, 2u, 3u, 17u, 65537u, 0x7fffffffu, UINT32_MAX}) {
            uint32_t j = (((step * k) >> inv.shift) * inv.factor) & inv.mask;
            assert(step * j == step * k);
            assert(j == k % ((uint64_t(1) << 32) / (step & -step)));
        }
    }
}
