#include <pthread.h>
#include <stdatomic.h>

static atomic_uint count;

static void *increment(void *unused) {
    atomic_fetch_add(&count, 1);
    return unused;
}

static void *split(void *unused) {
    unsigned snapshot = atomic_load(&count);
    atomic_store(&count, snapshot + 1);
    return unused;
}

void exact(void) {
    pthread_t child;
    pthread_create(&child, 0, increment, 0);
    increment(0);
    pthread_join(child, 0);
    __CPROVER_assert(count == 2, "two increments");
}

void lost(void) {
    pthread_t child;
    pthread_create(&child, 0, split, 0);
    split(0);
    pthread_join(child, 0);
    __CPROVER_assert(count == 2, "lost update");
}
