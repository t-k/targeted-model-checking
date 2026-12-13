#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <cassert>

// 親が先に設定した状態と、隔離に失敗した状態を別々に再現する。
static bool isolated, finished;
enum class Observation { Missing, Matching, Other, Denied };
static Observation observation=Observation::Missing;
static int result;
static pid_t simulatedGet(pid_t pid) {
    if (!finished)
        return getpgid(pid);
    if (observation==Observation::Matching)
        return pid;
    if (observation==Observation::Other)
        return getpgrp();
    errno = observation==Observation::Denied ? EPERM : ESRCH;
    return -1;
}
static int simulatedSet(pid_t pid, pid_t group) {
    if (pid && finished) {
        // 親の設定より先に子が終了し、終了値だけが回収可能になった状態を作る。
        siginfo_t info{};
        assert(waitid(P_PID,pid,&info,WEXITED|WNOWAIT)==0 && info.si_pid==pid);
        errno = ESRCH;
        return -1;
    }
    if (pid)
        return setpgid(pid, group);
    if (isolated)
        assert(setpgid(0, 0) == 0 || getpgrp() == getpid());
    errno = EPERM;
    return -1;
}
static pid_t simulatedGroup() { return isolated ? getpgrp() : getppid(); }

#define getpgid simulatedGet
#define setpgid simulatedSet
#define getpgrp simulatedGroup
#include "budget.hpp"
#undef getpgrp
#undef setpgid
#undef getpgid

int main() {
    auto work = [](int, char **) {
        assert(getpgrp() == getpid());
        return result;
    };
    isolated = true;
    for (int code : {10,0,2,124}) {
        result=code;
        finished=false;
        assert(supervised(5000, 0, nullptr, work)==code);
        finished=true;
        assert(supervised(5000, 0, nullptr, work)==code);
    }
    result=10;
    observation=Observation::Matching;
    assert(supervised(5000, 0, nullptr, work)==10);
    observation=Observation::Other;
    assert(supervised(5000, 0, nullptr, work)==2);
    observation=Observation::Denied;
    assert(supervised(5000, 0, nullptr, work)==2);
    finished=false;
    isolated = false;
    assert(supervised(5000, 0, nullptr, work) == 2);
}
