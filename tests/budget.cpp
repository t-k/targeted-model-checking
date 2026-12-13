#include <unistd.h>
#include <cerrno>
#include <cassert>

static pid_t parent;
static bool deny;
static int configure(pid_t pid, pid_t group) {
    // 子からの設定は常に失敗させ、親による設定の成否を切り替える。
    if (getpid() != parent || deny) {
        errno = EPERM;
        return -1;
    }
    return setpgid(pid, group);
}
#define setpgid configure
#include "budget.hpp"
#undef setpgid

static int run(int code, char **) {
    return getpgid(0) == getpid() ? code : 99;
}
int main() {
    parent = getpid();
    for (bool failed : {false, true}) {
        deny = failed;
        for (int code : {0, 10, 17})
            assert(supervised(3000, code, nullptr, run) == (failed ? 2 : code));
    }
}
