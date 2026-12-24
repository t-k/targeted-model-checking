#pragma once
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <stdexcept>
#include <string>
#include <vector>
#include "process_exit.hpp"
#include "watchdog.hpp"

// Verify independent entries in forked processes, one process per entry. Z3 and the allocator serialize threads of one
// process even when every thread owns its Z3 context, so threads can be slower than running the entries one after another.
// Workers run ordinary code after fork() without exec(), which POSIX allows only if the forking process has a single
// thread. The caller must have joined its own threads; the pool suspends the watchdog while it forks.
// The parent knows which entry each worker holds, so a worker that dies costs only the entry it was working on.
namespace entry_pool {

struct Result {
    int status = 2;
    std::string text;
};

// Fixed header of the one result that a worker process sends to its parent on the same machine.
struct Frame {
    uint64_t size;
    int32_t status;
};

// Name the signals that commonly end a verifier; the wording must not depend on the platform.
inline std::string describeEnd(int status) {
    if (WIFEXITED(status))
        return "worker exited with status " + std::to_string(WEXITSTATUS(status)) + " before reporting a result";
    const int sig = WTERMSIG(status);
    const char *name = sig == SIGKILL   ? " (SIGKILL), possibly out of memory"
                       : sig == SIGSEGV ? " (SIGSEGV)"
                       : sig == SIGABRT ? " (SIGABRT)"
                       : sig == SIGBUS  ? " (SIGBUS)"
                       : sig == SIGTERM ? " (SIGTERM)"
                                        : "";
    return "worker terminated by signal " + std::to_string(sig) + name;
}

inline bool sendAll(int fd, const char *data, size_t size) {
    while (size) {
        auto n = ::write(fd, data, size);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            return false;
        data += n;
        size -= static_cast<size_t>(n);
    }
    return true;
}

class Pool {
  public:
    using Task = std::function<Result(size_t)>;
    using Done = std::function<void(size_t, const Result &)>;
    using Lost = std::function<void(size_t, const std::string &)>; // The item and how its worker ended.

  private:
    struct Worker {
        pid_t pid;
        int fd;
        size_t item;
        bool delivered;
        std::string pending;
    };
    tmc_watchdog::Guard &watchdog;
    std::vector<Worker> workers;

    [[noreturn]] void work(int fd, pid_t parent, size_t item, const Task &task) {
        try {
            watchdog.adopt(parent);
            auto result = task(item);
            Frame frame{};
            frame.size = result.text.size();
            frame.status = result.status;
            bool sent = sendAll(fd, reinterpret_cast<const char *>(&frame), sizeof frame) &&
                        sendAll(fd, result.text.data(), result.text.size());
            ::close(fd); // The parent need not wait for the rest of this process to learn the result.
            exitWithoutCleanup(sent ? 0 : 2);
        } catch (...) {
            ::_exit(2);
        }
    }
    // Programs that anything else starts later must not hold the result pipes open.
    static bool openPipe(int (&fd)[2]) {
#ifdef __linux__
        return ::pipe2(fd, O_CLOEXEC) == 0;
#else
        if (::pipe(fd))
            return false;
        if (::fcntl(fd[0], F_SETFD, FD_CLOEXEC) == 0 && ::fcntl(fd[1], F_SETFD, FD_CLOEXEC) == 0)
            return true;
        ::close(fd[0]);
        ::close(fd[1]);
        return false;
#endif
    }
    bool spawn(size_t item, const Task &task) {
        int fd[2];
        if (!openPipe(fd))
            return false;
        auto parent = ::getpid();
        auto pid = ::fork();
        if (pid == 0) {
            ::close(fd[0]);
            for (auto &other : workers)
                if (other.fd >= 0)
                    ::close(other.fd);
            work(fd[1], parent, item, task);
        }
        ::close(fd[1]);
        if (pid < 0) {
            ::close(fd[0]);
            return false;
        }
        workers.push_back({pid, fd[0], item, false, {}});
        return true;
    }
    // Start workers for the next items until `count` of them run. The capacity was reserved, so nothing here can throw
    // while the watchdog is suspended.
    void fill(size_t count, size_t items, size_t &next, const Task &task) {
        if (next == items || workers.size() >= count)
            return;
        watchdog.suspend();
        while (next < items && workers.size() < count && spawn(next, task))
            ++next;
        watchdog.resume();
    }
    static int reap(Worker &worker) {
        ::close(worker.fd);
        worker.fd = -1;
        int status = 0;
        pid_t rc;
        while ((rc = ::waitpid(worker.pid, &status, 0)) < 0 && errno == EINTR)
            ;
        worker.pid = -1;
        if (rc < 0)
            throw std::runtime_error("waitpid");
        return status;
    }
    // Hand over the result as soon as it is complete.
    static void take(Worker &worker, const Done &done) {
        Frame frame{};
        if (worker.delivered || worker.pending.size() < sizeof frame)
            return;
        std::memcpy(&frame, worker.pending.data(), sizeof frame);
        if (worker.pending.size() - sizeof frame < frame.size)
            return;
        worker.delivered = true;
        done(worker.item, {frame.status, worker.pending.substr(sizeof frame, frame.size)});
    }
    // Read what a worker sent; true once it is gone.
    static bool drain(Worker &worker, const Done &done, const Lost &lost) {
        char buffer[65536];
        auto n = ::read(worker.fd, buffer, sizeof buffer);
        if (n < 0 && errno == EINTR)
            return false;
        if (n > 0) {
            worker.pending.append(buffer, static_cast<size_t>(n));
            take(worker, done);
            return false;
        }
        int status = reap(worker);
        if (!worker.delivered)
            lost(worker.item, describeEnd(status));
        return true;
    }

  public:
    explicit Pool(tmc_watchdog::Guard &guard) : watchdog(guard) {}
    Pool(const Pool &) = delete;
    Pool &operator=(const Pool &) = delete;
    // Workers remain only when a callback threw; nobody wants their results any more.
    ~Pool() {
        for (auto &worker : workers)
            if (worker.pid > 0) {
                ::kill(worker.pid, SIGKILL);
                ::close(worker.fd);
                while (::waitpid(worker.pid, nullptr, 0) < 0 && errno == EINTR)
                    ;
            }
    }

    // Run every item, at most `count` at a time, and report each exactly once, in the order in which they end. An item
    // runs in this process when no other process can be started.
    void run(size_t count, size_t items, const Task &task, const Done &done, const Lost &lost) {
        workers.reserve(count);
        for (size_t next = 0;;) {
            fill(count, items, next, task);
            if (workers.empty()) {
                if (next == items)
                    return;
                size_t item = next++;
                done(item, task(item));
                continue;
            }
            std::vector<pollfd> polls;
            for (auto &worker : workers)
                polls.push_back({worker.fd, POLLIN, 0});
            if (::poll(polls.data(), static_cast<nfds_t>(polls.size()), -1) < 0) {
                if (errno == EINTR)
                    continue;
                throw std::runtime_error("poll");
            }
            for (size_t i = polls.size(); i-- > 0;)
                if (polls[i].revents && drain(workers[i], done, lost))
                    workers.erase(workers.begin() + static_cast<std::ptrdiff_t>(i));
        }
    }
};

} // namespace entry_pool
