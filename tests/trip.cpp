#include "trip.hpp"
#include <cassert>

int main() {
    z3::context c;
    auto bv = [&](unsigned v) { return c.bv_val(v, 32); };
    for (unsigned from : {0u, 1u, 5u, UINT32_MAX - 1, UINT32_MAX})
        for (unsigned to : {0u, 1u, 5u, UINT32_MAX - 1, UINT32_MAX})
            for (bool up : {false, true})
                for (bool inclusive : {false, true})
                    for (unsigned step : {1u, 2u, 3u, UINT32_MAX}) {
                        auto t = native::trip(bv(from), bv(to), up, inclusive, step);
                        uint64_t distance = up ? uint64_t(to) - from : uint64_t(from) - to;
                        uint64_t n = 0;
                        if (from == to || (from < to) == up)
                            n = distance / step + (inclusive || distance % step != 0);
                        bool safe = n * step <= (up ? UINT32_MAX - from : from);
                        assert(t.safe.simplify().is_true() == safe);
                        if (safe)
                            assert(t.count.simplify().get_numeral_uint64() == n);
                    }
    for (unsigned k : {0u, 1u, 2u, 3u, 65537u, UINT32_MAX})
        assert(native::triangle(bv(k)).simplify().get_numeral_uint64() == uint32_t(uint64_t(k) * (k - 1) / 2));
}
