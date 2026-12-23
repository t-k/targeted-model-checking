#include "entry_pool.hpp"
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <pthread.h>
#ifdef __APPLE__
#include <mach/mach.h>
#else
#include <filesystem>
#endif

using entry_pool::Pool;
using entry_pool::Result;

static std::string kind(const std::map<size_t, Result> &got, size_t items) {
    return got.size() == items ? "all" : "some";
}

static size_t threads() {
#ifdef __APPLE__
    thread_act_array_t list;
    mach_msg_type_number_t count = 0;
    assert(::task_threads(::mach_task_self(), &list, &count) == KERN_SUCCESS);
    for (mach_msg_type_number_t i = 0; i < count; ++i)
        ::mach_port_deallocate(::mach_task_self(), list[i]);
    ::vm_deallocate(::mach_task_self(), reinterpret_cast<vm_address_t>(list), count * sizeof *list);
    return count;
#else
    std::filesystem::directory_iterator tasks("/proc/self/task");
    return static_cast<size_t>(std::distance(begin(tasks), end(tasks)));
#endif
}
static int descriptors(bool inheritable = false) {
    int count = 0;
    for (int fd = 0; fd < 256; ++fd) {
        int flags = ::fcntl(fd, F_GETFD);
        count += flags >= 0 && !(inheritable && (flags & FD_CLOEXEC));
    }
    return count;
}
// Threads and descriptors of the forking process at each fork.
static size_t threadsAtFork = 0;
static int descriptorsAtFork = 0;

// Run a scenario in a process of its own; return its exit code (or minus the signal) and its duration.
template <class Body> static std::pair<int, double> isolated(Body body) {
    auto start = std::chrono::steady_clock::now();
    pid_t pid = ::fork();
    assert(pid >= 0);
    if (!pid) {
        body();
        ::_exit(0);
    }
    int status = 0;
    assert(::waitpid(pid, &status, 0) == pid);
    std::chrono::duration<double> spent = std::chrono::steady_clock::now() - start;
    return {WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status), spent.count()};
}

// Suspending the watchdog neither extends its deadline nor hides one that passed meanwhile.
static void checkDeadline() {
    ::setenv("TMC_HELPER_TIMEOUT_MS", "1500", 1);
    for (int pause : {700, 2000}) {
        auto [code, seconds] = isolated([&] {
            tmc_watchdog::Guard guard("test");
            guard.suspend();
            ::usleep(static_cast<useconds_t>(pause) * 1000);
            guard.resume();
            ::sleep(60);
        });
        assert(code == 124 && seconds >= std::max(1.5, pause / 1000.0) - 0.05 && seconds < pause / 1000.0 + 1.45);
    }
    // A worker inherits what is left of the deadline of its parent instead of starting over.
    auto [code, seconds] = isolated([&] {
        tmc_watchdog::Guard guard("test");
        ::usleep(900000);
        guard.suspend();
        auto parent = ::getpid();
        auto child = isolated([&] {
            guard.adopt(parent);
            ::sleep(60);
        });
        assert(child.first == 124 && child.second < 1.4);
    });
    assert(code == 0 && seconds < 2.4);
    ::unsetenv("TMC_HELPER_TIMEOUT_MS");
}

// Workers end once the process that started them is gone, however it died.
static void checkOrphans() {
    int alive[2];
    assert(::pipe(alive) == 0);
    auto [code, seconds] = isolated([&] {
        tmc_watchdog::Guard guard("test");
        Pool pool(guard);
        assert(pool.start(3, 3, [](size_t item) {
            ::sleep(60);
            return Result{item, 0, ""};
        }));
        ::raise(SIGKILL);
    });
    assert(code == -SIGKILL && seconds < 10);
    ::close(alive[1]);
    char byte;
    // Every worker held the write end; end of file means that none is left.
    pollfd ended{alive[0], POLLIN, 0};
    assert(::poll(&ended, 1, 10000) == 1 && ::read(alive[0], &byte, 1) == 0);
    ::close(alive[0]);
}

int main() {
    checkDeadline();
    checkOrphans();
    assert(::pthread_atfork([] {
        // The kernel may list a joined thread for another moment; a watcher that still runs never goes away.
        size_t count = threads();
        for (int wait = 0; count > 1 && wait < 1000; ++wait, count = threads())
            ::usleep(1000);
        threadsAtFork = std::max(threadsAtFork, count);
        descriptorsAtFork = descriptors();
    }, nullptr, nullptr) == 0);
    const int plain = descriptors();
    tmc_watchdog::Guard watchdog("test");
    const int guarded = descriptors();
    const size_t guardedThreads = threads();
    assert(guardedThreads == 2 && guarded > plain);
    // Replies larger than a pipe buffer, empty replies, and binary data arrive intact, exactly once per item.
    for (size_t workers : {1, 2, 3, 8}) {
        for (size_t items : {1, 2, 7, 40}) {
            std::map<size_t, Result> got;
            auto text = [](size_t item) { return std::string(item % 3 ? item * 9973 : 0, static_cast<char>(item)); };
            Pool pool(watchdog);
            assert(pool.start(workers, items, [&](size_t item) {
                return Result{item, item % 2 ? 10 : 124, text(item)};
            }));
            assert(pool.collect([&](const Result &r) { assert(got.emplace(r.item, r).second); }));
            assert(kind(got, items) == "all");
            for (auto &[item, r] : got)
                assert(r.status == (item % 2 ? 10 : 124) && r.text == text(item));
        }
    }
    // A slow item occupies one worker only.
    {
        std::vector<size_t> order;
        Pool pool(watchdog);
        assert(pool.start(2, 6, [](size_t item) {
            if (!item)
                ::usleep(300000);
            return Result{item, 0, ""};
        }));
        assert(pool.collect([&](const Result &r) { order.push_back(r.item); }));
        assert(order.size() == 6 && order.back() == 0);
    }
    // A tool failure in any worker fails the batch.
    {
        Pool pool(watchdog);
        assert(pool.start(3, 9, [](size_t item) { return Result{item, item == 4 ? 2 : 0, "x"}; }));
        assert(!pool.collect([](const Result &) {}));
    }
    // A worker that dies, throws, or exits early must never look like a finished one.
    for (int how : {0, 1, 2}) {
        std::map<size_t, Result> got;
        Pool pool(watchdog);
        assert(pool.start(2, 6, [&](size_t item) {
            if (item == 3 && how == 0)
                ::raise(SIGKILL);
            if (item == 3 && how == 1)
                throw std::runtime_error("worker");
            if (item == 3)
                ::_exit(7);
            return Result{item, 0, std::string(100000, 'y')};
        }));
        bool failed = false;
        try {
            pool.collect([&](const Result &r) { got.emplace(r.item, r); });
        } catch (const std::runtime_error &) {
            failed = true;
        }
        assert(failed && !got.count(3) && kind(got, 6) == "some");
    }
    // Abandoned workers are stopped and reaped.
    {
        Pool pool(watchdog);
        assert(pool.start(2, 2, [](size_t item) {
            ::sleep(60);
            return Result{item, 0, ""};
        }));
    }
    // Each worker holds its own result pipe and its own watchdog, however many were started before it, and nothing that
    // a program started later could inherit.
    for (int round = 0; round < 50; ++round) {
        std::map<size_t, Result> got;
        Pool pool(watchdog);
        assert(pool.start(4, 4, [&](size_t item) {
            ::usleep(20000); // Leave one item to every worker.
            bool clean = descriptors() == guarded + 1 && descriptors(true) == plain && threads() == 2;
            return Result{item, clean ? 0 : 10, std::to_string(descriptors())};
        }));
        assert(threads() == guardedThreads && descriptors() == guarded + 4 && descriptors(true) == plain);
        assert(pool.collect([&](const Result &r) { assert(r.status == 0 && got.emplace(r.item, r).second); }));
        assert(got.size() == 4 && descriptors() == guarded);
    }
    // The watcher was gone, together with its descriptors, whenever the pool forked.
    assert(threadsAtFork == 1 && descriptorsAtFork <= plain + 2 + 3);
    assert(::waitpid(-1, nullptr, WNOHANG) == -1 && errno == ECHILD);
    std::cout << "Entry pool checks passed\n";
}
