#pragma once
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <new>
#include <stdexcept>
#include <string>
#include <vector>
#include "watchdog.hpp"

// Verify independent entries in forked processes. Z3 and the allocator serialize threads of one process even when every
// thread owns its Z3 context, so threads can be slower than running the entries one after another.
// Workers run ordinary code after fork() without exec(), which POSIX allows only if the forking process has a single
// thread. The caller must have joined its own threads; the pool suspends the watchdog while it forks.
namespace entry_pool {

struct Result {
    size_t item = 0;
    int status = 2;
    std::string text;
};

// Fixed header of one result sent from a worker process to its parent on the same machine.
struct Frame {
    uint64_t item, size;
    int32_t status;
};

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
    struct Worker {
        pid_t pid;
        int fd;
        std::string pending;
    };
    tmc_watchdog::Guard &watchdog;
    std::vector<Worker> workers;
    std::atomic<size_t> *next = nullptr;

    // Hand out items one at a time so that a slow entry never holds back the others.
    [[noreturn]] void work(int fd, pid_t parent, size_t items, const std::function<Result(size_t)> &run) {
        try {
            watchdog.adopt(parent);
            for (size_t item; (item = next->fetch_add(1)) < items;) {
                auto result = run(item);
                Frame frame{};
                frame.item = item;
                frame.size = result.text.size();
                frame.status = result.status;
                if (!sendAll(fd, reinterpret_cast<const char *>(&frame), sizeof frame) ||
                    !sendAll(fd, result.text.data(), result.text.size()))
                    ::_exit(2);
                if (result.status == 2)
                    break;
            }
            ::_exit(0);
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
    void spawn(size_t items, const std::function<Result(size_t)> &run) {
        int fd[2];
        if (!openPipe(fd))
            return;
        auto parent = ::getpid();
        auto pid = ::fork();
        if (pid == 0) {
            ::close(fd[0]);
            for (auto &other : workers)
                ::close(other.fd);
            work(fd[1], parent, items, run);
        }
        ::close(fd[1]);
        if (pid < 0)
            ::close(fd[0]);
        else
            workers.push_back({pid, fd[0], {}});
    }
    // Extract the complete results received so far.
    static void take(Worker &worker, const std::function<void(Result)> &done) {
        size_t at = 0;
        Frame frame{};
        while (worker.pending.size() - at >= sizeof frame) {
            std::memcpy(&frame, worker.pending.data() + at, sizeof frame);
            if (worker.pending.size() - at - sizeof frame < frame.size)
                break;
            done({static_cast<size_t>(frame.item), frame.status,
                  worker.pending.substr(at + sizeof frame, frame.size)});
            at += sizeof frame + frame.size;
        }
        worker.pending.erase(0, at);
    }
    // Reap one worker; true only when it delivered everything and exited cleanly.
    static bool reap(Worker &worker) {
        ::close(worker.fd);
        worker.fd = -1;
        int status = 0;
        pid_t rc;
        while ((rc = ::waitpid(worker.pid, &status, 0)) < 0 && errno == EINTR)
            ;
        worker.pid = -1;
        return rc > 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0 && worker.pending.empty();
    }

  public:
    explicit Pool(tmc_watchdog::Guard &guard) : watchdog(guard) {}
    Pool(const Pool &) = delete;
    Pool &operator=(const Pool &) = delete;
    // Workers still running here are obsolete: the batch already failed.
    ~Pool() {
        for (auto &worker : workers)
            if (worker.pid > 0) {
                ::kill(worker.pid, SIGKILL);
                reap(worker);
            }
        if (next)
            ::munmap(next, sizeof *next);
    }

    // Start up to `count` workers. False when none could start, so the caller must run the items itself.
    bool start(size_t count, size_t items, const std::function<Result(size_t)> &run) {
        void *shared = ::mmap(nullptr, sizeof *next, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
        if (shared == MAP_FAILED)
            return false;
        next = new (shared) std::atomic<size_t>(0);
        static_assert(std::atomic<size_t>::is_always_lock_free, "the item counter is shared between processes");
        workers.reserve(count); // So that nothing between suspend() and resume() can throw.
        watchdog.suspend();
        for (size_t i = 0; i < count; ++i)
            spawn(items, run);
        watchdog.resume();
        return !workers.empty();
    }
    // Deliver results in completion order. False when a worker reported a tool failure or ended abnormally.
    bool collect(const std::function<void(const Result &)> &done) {
        bool ok = true;
        while (ok) {
            std::vector<pollfd> polls;
            std::vector<Worker *> active;
            for (auto &worker : workers)
                if (worker.fd >= 0) {
                    polls.push_back({worker.fd, POLLIN, 0});
                    active.push_back(&worker);
                }
            if (active.empty())
                return true;
            if (::poll(polls.data(), static_cast<nfds_t>(polls.size()), -1) < 0) {
                if (errno == EINTR)
                    continue;
                throw std::runtime_error("poll");
            }
            for (size_t i = 0; i < active.size() && ok; ++i) {
                if (!polls[i].revents)
                    continue;
                char buffer[65536];
                auto n = ::read(active[i]->fd, buffer, sizeof buffer);
                if (n < 0 && errno == EINTR)
                    continue;
                if (n > 0) {
                    active[i]->pending.append(buffer, static_cast<size_t>(n));
                    take(*active[i], [&](Result result) {
                        ok = ok && result.status != 2;
                        done(result);
                    });
                } else if (!reap(*active[i])) {
                    throw std::runtime_error("entry worker terminated abnormally");
                }
            }
        }
        return false;
    }
};

} // namespace entry_pool
