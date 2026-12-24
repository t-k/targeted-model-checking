#include "entry_pool.hpp"
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <pthread.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <thread>
#ifdef __APPLE__
#include <mach/mach.h>
#else
#include <filesystem>
#endif

using entry_pool::Pool;
using entry_pool::Result;

// What a pool reported about each item; reporting one twice is an error.
struct Reports {
    std::map<size_t, Result> done;
    std::map<size_t, std::string> lost;
    std::vector<size_t> order;
    void run(tmc_watchdog::Guard &guard, size_t workers, size_t items, const Pool::Task &task) {
        Pool(guard).run(workers, items, task,
                        [&](size_t item, const Result &r) {
                            assert(!lost.count(item) && done.emplace(item, r).second);
                            order.push_back(item);
                        },
                        [&](size_t item, const std::string &why) {
                            assert(!done.count(item) && lost.emplace(item, why).second);
                        });
        assert(done.size() + lost.size() == items);
    }
};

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
        int started[2];
        assert(::pipe(started) == 0);
        std::thread killer([&] {
            char bytes[3];
            for (size_t got = 0; got < sizeof bytes;)
                got += static_cast<size_t>(std::max<ssize_t>(::read(started[0], bytes, sizeof bytes), 0));
            ::raise(SIGKILL);
        });
        Reports().run(guard, 3, 3, [&](size_t) {
            assert(::write(started[1], "x", 1) == 1);
            ::sleep(60);
            return Result{0, ""};
        });
    });
    assert(code == -SIGKILL && seconds < 10);
    ::close(alive[1]);
    char byte;
    // Every worker held the write end; end of file means that none is left.
    pollfd ended{alive[0], POLLIN, 0};
    assert(::poll(&ended, 1, 10000) == 1 && ::read(alive[0], &byte, 1) == 0);
    ::close(alive[0]);
}

// Items still get their results when no process can be started.
static void checkNoProcess() {
    auto [code, seconds] = isolated([] {
        // RLIMIT_NOFILE caps descriptor numbers, not the count of open ones; CI runners often leave gaps above fd 2.
        int freeFd = 0;
        while (::fcntl(freeFd, F_GETFD) >= 0)
            ++freeFd;
        tmc_watchdog::Guard guard("test");
        struct rlimit limit{0, 0};
        assert(::getrlimit(RLIMIT_NOFILE, &limit) == 0);
        limit.rlim_cur = static_cast<rlim_t>(freeFd); // Even after pausing the watchdog, no descriptor is left for a pipe.
        assert(::setrlimit(RLIMIT_NOFILE, &limit) == 0);
        auto self = ::getpid();
        Reports got;
        got.run(guard, 4, 5, [&](size_t) { return Result{::getpid() == self ? 0 : 10, "x"}; });
        assert(got.done.size() == 5);
        for (auto &[item, r] : got.done)
            assert(r.status == 0);
    });
    assert(code == 0 && seconds < 20);
}

int main() {
    checkDeadline();
    checkOrphans();
    checkNoProcess();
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
            Reports got;
            auto text = [](size_t item) { return std::string(item % 3 ? item * 9973 : 0, static_cast<char>(item)); };
            got.run(watchdog, workers, items, [&](size_t item) { return Result{item % 2 ? 10 : 124, text(item)}; });
            assert(got.lost.empty());
            for (auto &[item, r] : got.done)
                assert(r.status == (item % 2 ? 10 : 124) && r.text == text(item));
        }
    }
    // A slow item occupies one worker only.
    {
        Reports got;
        got.run(watchdog, 2, 6, [](size_t item) {
            if (!item)
                ::usleep(300000);
            return Result{0, ""};
        });
        assert(got.order.size() == 6 && got.order.back() == 0);
    }
    // A tool failure concerns its own item only.
    {
        Reports got;
        got.run(watchdog, 3, 9, [](size_t item) { return Result{item == 4 ? 2 : 0, "x"}; });
        assert(got.lost.empty() && got.done.size() == 9 && got.done.at(4).status == 2 && got.done.at(5).status == 0);
    }
    // A worker that dies, throws, or exits early never looks like a finished one and costs no other result, whether it
    // sent nothing or half a result, and however many workers there are.
    const std::pair<std::function<void()>, const char *> ends[] = {
        {[] { ::raise(SIGKILL); }, "worker terminated by signal 9 (SIGKILL), possibly out of memory"},
        {[] { ::signal(SIGABRT, SIG_DFL); ::raise(SIGABRT); }, "worker terminated by signal 6 (SIGABRT)"},
        {[] { throw std::runtime_error("worker"); }, "worker exited with status 2 before reporting a result"},
        {[] { ::_exit(7); }, "worker exited with status 7 before reporting a result"},
        {[] { ::_exit(0); }, "worker exited with status 0 before reporting a result"},
    };
    for (auto &each : ends)
        for (size_t workers : {1, 2, 6}) {
            Reports got;
            got.run(watchdog, workers, 6, [&](size_t item) {
                if (item == 0 || item == 3)
                    each.first();
                return Result{0, std::string(100000, 'y')};
            });
            assert(got.lost.size() == 2 && got.lost.at(0) == each.second && got.lost.at(3) == each.second);
            for (auto &[item, r] : got.done)
                assert(r.status == 0 && r.text.size() == 100000);
        }
    // A result that arrived only in part is not a result.
    {
        Reports got;
        int pipeOf = -1;
        got.run(watchdog, 2, 2, [&](size_t item) {
            if (item == 0) {
                for (int fd = 3; fd < 256; ++fd) { // The worker's only pipe is its result pipe.
                    struct stat info;
                    if (::fstat(fd, &info) == 0 && S_ISFIFO(info.st_mode) && (::fcntl(fd, F_GETFL) & O_ACCMODE) == O_WRONLY)
                        pipeOf = fd;
                }
                entry_pool::Frame frame{10, 0};
                assert(pipeOf >= 0 && ::write(pipeOf, &frame, sizeof frame) == sizeof frame &&
                       ::write(pipeOf, "PASS", 4) == 4);
                ::raise(SIGKILL);
            }
            return Result{0, "ok"};
        });
        assert(got.lost.count(0) && got.done.at(1).text == "ok");
    }
    // The result counts as soon as it is complete, even if the worker then takes its time to end.
    {
        auto start = std::chrono::steady_clock::now();
        double seen = 0;
        Pool(watchdog).run(1, 1, [](size_t) {
            static struct Slow { ~Slow() { ::sleep(5); } } slow; // Runs only if the worker cleans up after itself.
            return Result{0, ""};
        }, [&](size_t, const Result &) {
            seen = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        }, [](size_t, const std::string &) { assert(false); });
        assert(seen < 4);
    }
    // Workers are stopped and reaped when the caller gives up.
    {
        bool failed = false;
        try {
            Pool(watchdog).run(2, 2, [](size_t item) {
                if (item)
                    ::sleep(60);
                return Result{0, ""};
            }, [](size_t, const Result &) { throw std::runtime_error("full disk"); }, [](size_t, const std::string &) {});
        } catch (const std::runtime_error &) {
            failed = true;
        }
        assert(failed);
    }
    // Each worker holds its own result pipe and its own watchdog, however many were started before it, and nothing that
    // a program started later could inherit.
    for (int round = 0; round < 50; ++round) {
        Reports got;
        got.run(watchdog, 4, 6, [&](size_t) {
            ::usleep(20000); // Keep several workers running at a time.
            bool clean = descriptors() == guarded + 1 && descriptors(true) == plain && threads() == 2;
            return Result{clean ? 0 : 10, std::to_string(descriptors())};
        });
        for (auto &[item, r] : got.done)
            assert(r.status == 0);
        assert(got.done.size() == 6 && threads() == guardedThreads && descriptors() == guarded);
    }
    // The watcher was gone, together with its descriptors, whenever the pool forked.
    assert(threadsAtFork == 1 && descriptorsAtFork <= plain + 2 + 3);
    assert(::waitpid(-1, nullptr, WNOHANG) == -1 && errno == ECHILD);
    std::cout << "Entry pool checks passed\n";
}
