#pragma once
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <unistd.h>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <optional>
#include <string>
#include <thread>
#ifdef __APPLE__
#include <sys/event.h>
#endif
#ifdef __linux__
#include <sys/prctl.h>
#endif

namespace tmc_watchdog {

inline constexpr unsigned defaultHelperTimeoutMs = 600000; // 10 minutes
inline constexpr unsigned maxTimeoutMs = 999999999;

inline std::optional<unsigned> parseTimeoutMs(const char *val) {
    if (!val || !*val)
        return std::nullopt;
    std::string s(val);
    if (s.size() > 9 || (s.size() > 1 && s[0] == '0') ||
        s.find_first_not_of("0123456789") != std::string::npos)
        return std::nullopt;
    return static_cast<unsigned>(std::stoul(s));
}

inline std::optional<pid_t> parsePid(const char *val) {
    if (!val || !*val)
        return std::nullopt;
    std::string s(val);
    if (s.size() > 20 || s[0] == '0' ||
        s.find_first_not_of("0123456789") != std::string::npos)
        return std::nullopt;
    errno = 0;
    char *end = nullptr;
    unsigned long long parsed = std::strtoull(s.c_str(), &end, 10);
    if (errno != 0 || end != s.c_str() + s.size() || parsed <= 1 ||
        parsed > static_cast<unsigned long long>(std::numeric_limits<pid_t>::max()))
        return std::nullopt;
    return static_cast<pid_t>(parsed);
}

inline int parseLifetimeFd(const char *val) {
    if (!val || !*val)
        return -1;
    std::string s(val);
    if (s.size() > 10 || s[0] == '0' ||
        s.find_first_not_of("0123456789") != std::string::npos)
        return -1;
    errno = 0;
    char *end = nullptr;
    unsigned long long parsed = std::strtoull(s.c_str(), &end, 10);
    if (errno != 0 || end != s.c_str() + s.size() || parsed < 3 ||
        parsed > static_cast<unsigned long long>(std::numeric_limits<int>::max()))
        return -1;
    int fd = static_cast<int>(parsed);
    return ::fcntl(fd, F_GETFD) >= 0 ? fd : -1;
}

inline void writeDiagNonBlocking(const char *label, const char *reason) {
    char buf[160];
    int n = std::snprintf(buf, sizeof(buf), "%s: %s\n", label, reason);
    if (n <= 0)
        return;
    size_t len = static_cast<size_t>(n) < sizeof(buf) ? static_cast<size_t>(n) : sizeof(buf) - 1;
    // Called immediately before _exit(): ignore SIGPIPE so a closed stderr pipe never alters exit code,
    // and check POLLOUT without mutating the shared open file description's O_NONBLOCK flag.
    struct sigaction ign{};
    ign.sa_handler = SIG_IGN;
    sigemptyset(&ign.sa_mask);
    ::sigaction(SIGPIPE, &ign, nullptr);
    struct pollfd pfd{};
    pfd.fd = STDERR_FILENO;
    pfd.events = POLLOUT;
    int rc = ::poll(&pfd, 1, 0);
    if (rc > 0 && (pfd.revents & POLLOUT) && !(pfd.revents & (POLLERR | POLLHUP | POLLNVAL))) {
        ssize_t written = ::write(STDERR_FILENO, buf, len);
        (void)written;
    }
}

[[noreturn]] inline void terminateParentDead(const char *label) {
    writeDiagNonBlocking(label, "parent exited, stopping");
    _exit(128 + SIGTERM);
}

[[noreturn]] inline void terminateWallTimeout(const char *label) {
    writeDiagNonBlocking(label, "helper wall timeout exceeded");
    _exit(124);
}

inline bool fdClosedOrReadable(int fd) {
    if (fd < 0)
        return false;
    struct pollfd pfd{};
    pfd.fd = fd;
    pfd.events = POLLIN;
    int rc = ::poll(&pfd, 1, 0);
    return rc > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL));
}

// Watches the parent process, an optional lifetime descriptor, and a deadline from a thread of its own. The watcher can
// be suspended around fork(), which may only continue with ordinary code in the child of a single-threaded process.
class Guard {
    const char *label;
    pid_t expectedParent = -1;
    int lifetimeFd = -1;
    unsigned timeoutMs = 0;
    std::chrono::steady_clock::time_point deadline{}; // Fixed at construction, so suspending never extends it.
    std::atomic<bool> stopping{false};
    std::thread watcher;
#ifdef __APPLE__
    int kq = -1;
#else
    int wakePipe[2] = {-1, -1};
#endif

    void run() {
        using namespace std::chrono;
        const bool hasDeadline = timeoutMs > 0;
#ifdef __APPLE__
        if (kq >= 0) {
            for (;;) {
                if (stopping.load(std::memory_order_acquire))
                    return;
                if (expectedParent > 1 && ::getppid() != expectedParent)
                    terminateParentDead(label);
                if (fdClosedOrReadable(lifetimeFd))
                    terminateParentDead(label);
                long waitMs = 100;
                if (hasDeadline) {
                    auto now = steady_clock::now();
                    if (now >= deadline)
                        terminateWallTimeout(label);
                    auto rem = duration_cast<milliseconds>(deadline - now).count();
                    if (rem < waitMs)
                        waitMs = rem > 0 ? rem : 1;
                }
                struct timespec ts{};
                ts.tv_sec = waitMs / 1000;
                ts.tv_nsec = (waitMs % 1000) * 1000000L;
                struct kevent events[4];
                int n = ::kevent(kq, nullptr, 0, events, 4, &ts);
                if (stopping.load(std::memory_order_acquire))
                    return;
                if (n > 0) {
                    for (int i = 0; i < n; ++i) {
                        if (events[i].filter == EVFILT_PROC)
                            terminateParentDead(label);
                        if (events[i].filter == EVFILT_READ &&
                            static_cast<int>(events[i].ident) == lifetimeFd)
                            terminateParentDead(label);
                    }
                }
            }
        }
#endif
        for (;;) {
            if (stopping.load(std::memory_order_acquire))
                return;
            if (expectedParent > 1 && ::getppid() != expectedParent)
                terminateParentDead(label);
            if (fdClosedOrReadable(lifetimeFd))
                terminateParentDead(label);
            long waitMs = 100;
            if (hasDeadline) {
                auto now = steady_clock::now();
                if (now >= deadline)
                    terminateWallTimeout(label);
                auto rem = duration_cast<milliseconds>(deadline - now).count();
                if (rem < waitMs)
                    waitMs = rem > 0 ? rem : 1;
            }
#ifdef __APPLE__
            std::this_thread::sleep_for(milliseconds(waitMs));
#else
            struct pollfd pfds[2];
            nfds_t nfds = 0;
            if (wakePipe[0] >= 0) {
                pfds[nfds].fd = wakePipe[0];
                pfds[nfds].events = POLLIN;
                ++nfds;
            }
            if (lifetimeFd >= 0) {
                pfds[nfds].fd = lifetimeFd;
                pfds[nfds].events = POLLIN;
                ++nfds;
            }
            if (nfds > 0) {
                int rc = ::poll(pfds, nfds, static_cast<int>(waitMs));
                if (stopping.load(std::memory_order_acquire))
                    return;
                if (rc > 0 && lifetimeFd >= 0) {
                    for (nfds_t i = 0; i < nfds; ++i) {
                        if (pfds[i].fd == lifetimeFd &&
                            (pfds[i].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)))
                            terminateParentDead(label);
                    }
                }
            } else {
                std::this_thread::sleep_for(milliseconds(waitMs));
            }
#endif
        }
    }

    // Watch from here on; the parent may have changed or the deadline may have passed while nobody was watching.
    void start() {
        if (expectedParent > 1 && ::getppid() != expectedParent)
            terminateParentDead(label);
        if (fdClosedOrReadable(lifetimeFd))
            terminateParentDead(label);
#ifdef __linux__
        if (expectedParent > 1) {
            ::prctl(PR_SET_PDEATHSIG, SIGTERM);
            if (::getppid() != expectedParent)
                terminateParentDead(label);
        }
#endif

        if (expectedParent <= 1 && lifetimeFd < 0 && timeoutMs == 0)
            return;
        stopping.store(false, std::memory_order_release);

#ifdef __APPLE__
        kq = ::kqueue();
        if (kq >= 0) {
            ::fcntl(kq, F_SETFD, FD_CLOEXEC);
            struct kevent reg{};
            EV_SET(&reg, 1, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, nullptr);
            ::kevent(kq, &reg, 1, nullptr, 0, nullptr);
            if (expectedParent > 1) {
                struct kevent ev{};
                EV_SET(&ev, static_cast<uintptr_t>(expectedParent), EVFILT_PROC,
                       EV_ADD | EV_ONESHOT | EV_RECEIPT, NOTE_EXIT, 0, nullptr);
                struct kevent out{};
                struct timespec zero{0, 0};
                int rc = ::kevent(kq, &ev, 1, &out, 1, &zero);
                if (rc < 0 && errno == ESRCH)
                    terminateParentDead(label);
                if (rc > 0 && (out.flags & EV_ERROR) && out.data == ESRCH)
                    terminateParentDead(label);
                if (rc > 0 && out.filter == EVFILT_PROC && !(out.flags & EV_ERROR))
                    terminateParentDead(label);
            }
            if (lifetimeFd >= 0) {
                struct kevent ev{};
                EV_SET(&ev, static_cast<uintptr_t>(lifetimeFd), EVFILT_READ,
                       EV_ADD | EV_RECEIPT, 0, 0, nullptr);
                struct kevent out{};
                struct timespec zero{0, 0};
                int rc = ::kevent(kq, &ev, 1, &out, 1, &zero);
                if (rc > 0 && (out.flags & EV_ERROR) && out.data != 0)
                    terminateParentDead(label);
                if (rc > 0 && out.filter == EVFILT_READ && !(out.flags & EV_ERROR))
                    terminateParentDead(label);
            }
        }
#else
        if (::pipe(wakePipe) == 0) {
            ::fcntl(wakePipe[0], F_SETFD, FD_CLOEXEC);
            ::fcntl(wakePipe[1], F_SETFD, FD_CLOEXEC);
        }
#endif
        watcher = std::thread([this] { run(); });
    }

    // Join the watcher and close every descriptor it used.
    void stop() {
        stopping.store(true, std::memory_order_release);
#ifdef __APPLE__
        if (kq >= 0) {
            struct kevent trig{};
            EV_SET(&trig, 1, EVFILT_USER, 0, NOTE_TRIGGER, 0, nullptr);
            ::kevent(kq, &trig, 1, nullptr, 0, nullptr);
        }
#else
        if (wakePipe[1] >= 0) {
            char b = 1;
            ssize_t n = ::write(wakePipe[1], &b, 1);
            (void)n;
        }
#endif
        if (watcher.joinable())
            watcher.join();
#ifdef __APPLE__
        if (kq >= 0)
            ::close(kq);
        kq = -1;
#else
        if (wakePipe[0] >= 0)
            ::close(wakePipe[0]);
        if (wakePipe[1] >= 0)
            ::close(wakePipe[1]);
        wakePipe[0] = wakePipe[1] = -1;
#endif
    }

  public:
    explicit Guard(const char *name, unsigned defaultLimitMs = defaultHelperTimeoutMs) : label(name) {
        auto parsedLimit = parseTimeoutMs(std::getenv("TMC_HELPER_TIMEOUT_MS"));
        timeoutMs = parsedLimit ? *parsedLimit : defaultLimitMs;

        auto envParent = parsePid(std::getenv("TMC_PARENT_PID"));
        pid_t currentParent = ::getppid();
        if (envParent) {
            expectedParent = *envParent;
        } else if (currentParent > 1) {
            expectedParent = currentParent;
        }

        lifetimeFd = parseLifetimeFd(std::getenv("TMC_LIFETIME_FD"));
        deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
        start();
    }

    Guard(const Guard &) = delete;
    Guard &operator=(const Guard &) = delete;
    ~Guard() { stop(); }

    // Leave the process without the watcher thread and its descriptors until resume() or adopt().
    void suspend() { stop(); }
    void resume() { start(); }
    // Resume in a process just forked from the guarded one: watch that process instead, under the same deadline.
    void adopt(pid_t parent) {
        expectedParent = parent;
        start();
    }
};

} // namespace tmc_watchdog
