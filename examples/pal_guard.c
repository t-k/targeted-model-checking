#include <stdint.h>
#include "pal.h"

uint32_t quotient(uint32_t x, uint32_t d)
    _requires(d != 0u)
    _requires(d <= 16u)
    _ensures(return == (x / d))
{
    uint32_t result = x / d;
    return result;
}
