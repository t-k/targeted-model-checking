#include <unistd.h>
#include <cerrno>
#include <cassert>

// 親が先に設定した状態と、隔離に失敗した状態を別々に再現する。
static bool isolated;
static int simulatedSet(pid_t pid, pid_t group) {
    if (pid)
        return setpgid(pid, group);
    if (isolated)
        assert(setpgid(0, 0) == 0 || getpgrp() == getpid());
    errno = EPERM;
    return -1;
}
static pid_t simulatedGroup() { return isolated ? getpgrp() : getppid(); }

#define setpgid simulatedSet
#define getpgrp simulatedGroup
#include "budget.hpp"
#undef getpgrp
#undef setpgid

int main() {
    auto work = [](int, char **) {
        assert(getpgrp() == getpid());
        return 10;
    };
    isolated = true;
    assert(supervised(5000, 0, nullptr, work) == 10);
    isolated = false;
    assert(supervised(5000, 0, nullptr, work) == 2);
}
