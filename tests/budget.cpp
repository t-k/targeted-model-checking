#include <unistd.h>
#include <cerrno>
#include <cassert>
#include <iostream>
#include <thread>

static pid_t parent;
enum class Event { Normal, Denied, ReadError, Interrupted };
static Event event;
static ssize_t receive(int fd, void *buf, size_t count) {
    if (event == Event::Interrupted) {
        event = Event::Normal;
        errno = EINTR;
        return -1;
    }
    auto result = read(fd, buf, count);
    if (event == Event::ReadError) {
        errno = EIO;
        return -1;
    }
    return result;
}
static int configure(pid_t pid, pid_t group) {
    // Always fail setpgid from the child, and toggle whether the parent call succeeds.
    if (getpid() != parent || event == Event::Denied) {
        errno = EPERM;
        return -1;
    }
    return setpgid(pid, group);
}
#define read receive
#define setpgid configure
#include "budget.hpp"
#undef setpgid
#undef read

static int run(int code, char **) {
    return getpgid(0) == getpid() ? code : 99;
}
int main() {
    parent = getpid();
    for (auto scenario : {Event::Normal, Event::Denied, Event::ReadError, Event::Interrupted}) {
        event = scenario;
        bool failed = event == Event::Denied || event == Event::ReadError;
        for (int code : {0, 10, 17})
            assert(supervised(3000, code, nullptr, run) == (failed ? 2 : code));
    }
}
