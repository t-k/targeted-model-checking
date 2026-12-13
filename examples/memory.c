#include <stdint.h>

struct Item {
    uint32_t key;
    uint16_t count;
};

static void bump(struct Item *item) {
    item->count++;
}

void valid(unsigned i) {
    struct Item items[3] = {{1, 2}, {3, 4}, {5, 6}};
    __CPROVER_assume(i < 3);
    bump(&items[i]);
    __CPROVER_assert(items[i].count == items[i].key + 2, "updated count");
}

void invalid(unsigned i) {
    struct Item items[3] = {0};
    __CPROVER_assume(i <= 3);
    bump(&items[i]);
}
