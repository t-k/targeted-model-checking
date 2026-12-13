#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifdef C2PULSE
#include "pal.h"
#else
#define _array
#define _requires(...)
#define _ensures(...)
#define _invariant(...)
#endif

bool same_clause(_array const uint8_t *a, _array const uint8_t *b, size_t n)
    _requires(a._length == n && b._length == n)
    _ensures(return == _forall(size_t k, k < n ==> a[k] == b[k]))
{
    size_t i = 0;
    while (i < n)
        _invariant(i <= n)
        _invariant(a._length == n && b._length == n)
        _invariant(_forall(size_t j, j < i ==> a[j] == b[j]))
    {
        if (a[i] != b[i]) return false;
        i++;
    }
    return true;
}
