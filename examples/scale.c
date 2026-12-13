#include <stdint.h>
#include "pal.h"
uint32_t tmc_scale(uint32_t x)
    _ensures(return == (30u * x))
{
    return (13u * x) + (17u * x);
}
