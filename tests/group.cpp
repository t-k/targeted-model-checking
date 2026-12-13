#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <cassert>
#include <csignal>

enum class Observation { Missing, Matching, Other, Denied };
enum class Death { None, Before, After };
static Observation observation;
static Death death;
static pid_t child;

static pid_t simulatedGet(pid_t pid) {
    assert(pid == 0);
    if (observation == Observation::Matching)
        return getpgid(0);
    if (observation == Observation::Other)
        return getppid();
    errno = observation == Observation::Denied ? EPERM : ESRCH;
    return -1;
}
static int simulatedSet(pid_t pid, pid_t group) {
    assert(pid > 0 && pid == group);
    child = pid;
    if (death != Death::Before)
        assert(setpgid(pid, group) == 0);
    if (death == Death::None)
        return 0;
    // Reproduce a waiting child dying before notification, both before and after setpgid.
    assert(kill(pid, SIGKILL) == 0);
    siginfo_t info{};
    assert(waitid(P_PID, pid, &info, WEXITED | WNOWAIT) == 0 && info.si_pid == pid);
    if (death == Death::After)
        return 0;
    errno = ESRCH;
    return -1;
}

#define getpgid simulatedGet
#define setpgid simulatedSet
#include "budget.hpp"
#undef setpgid
#undef getpgid

static void check(int code, int expected) {
    auto work = [](int value, char **) {
        return getpgrp() == getpid() ? value : 99;
    };
    assert(supervised(5000, code, nullptr, work) == expected);
    assert(child > 0 && waitpid(child, nullptr, WNOHANG) == -1 && errno == ECHILD);
}

int main() {
    observation = Observation::Matching;
    for (int code : {10, 0, 2, 124})
        check(code, code);
    for (auto phase : {Death::Before, Death::After}) {
        death = phase;
        check(10, 2);
    }
    death = Death::None;
    for (auto state : {Observation::Other, Observation::Denied, Observation::Missing}) {
        observation = state;
        check(10, 2);
    }
}
