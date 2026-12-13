#include <stdint.h>
#include "pal.h"

uint64_t mix(uint64_t left, uint64_t right)
    _ensures(return == (left ^ right))
{
    uint64_t value = left ^ right;
    return value;
}
