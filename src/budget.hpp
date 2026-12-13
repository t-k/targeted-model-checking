#pragma once
#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstdio>
#include <iostream>
#include <thread>
#ifdef __linux__
#include <sys/prctl.h>
#endif

namespace tmc_budget {
inline volatile sig_atomic_t interrupted = 0;
inline void interrupt(int sig) { interrupted = sig; }

// Catch interrupts in the single-threaded CLI before forking.
struct Signals {
    struct sigaction previous[3]{};
    const int names[3] = {SIGINT, SIGTERM, SIGHUP};
    unsigned installed = 0;
    bool install() {
        struct sigaction action{};
        action.sa_handler = interrupt;
        sigemptyset(&action.sa_mask);
        interrupted = 0;
        for (int sig : names) {
            if (sigaction(sig, &action, &previous[installed]))
                return false;
            ++installed;
        }
        return true;
    }
    void restore() {
        while (installed) {
            --installed;
            sigaction(names[installed], &previous[installed], nullptr);
        }
    }
    ~Signals() { restore(); }
};

inline void stop(pid_t worker) {
    // Reaping hasn't happened yet so the PID cannot be reused; stop only its dedicated process group.
    kill(-worker, SIGTERM);
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
    if (kill(-worker, 0) == 0)
        kill(-worker, SIGKILL);
    while (waitpid(worker, nullptr, 0) < 0 && errno == EINTR) {
    }
#ifdef __linux__
    // Reap adopted grandchildren even in containers where PID 1 does not reap zombies.
    while (waitpid(-worker, nullptr, 0) >= 0 || errno == EINTR) {
    }
#endif
}
} // namespace tmc_budget

inline int supervised(unsigned timeout_ms, int argc, char **argv, int (*worker)(int, char **)) {
    if (!timeout_ms)
        return worker(argc, argv);
    using namespace std::chrono;
    auto deadline = steady_clock::now() + milliseconds(timeout_ms);
    tmc_budget::Signals signals;
    auto error = [](const char *operation) {
        std::perror(operation);
        return 2;
    };
    if (!signals.install())
        return error("tmc: sigaction");
#ifdef __linux__
    if (prctl(PR_SET_CHILD_SUBREAPER, 1) != 0)
        return error("tmc: prctl");
#endif
    std::cout.flush();
    std::cerr.flush();
    // Only the parent sets the process group; the child waits for pipe EOF before starting verification.
    int gate[2];
    if (pipe(gate))
        return error("tmc: pipe");
    pid_t pid = fork();
    if (pid < 0) {
        int rc = error("tmc: fork");
        close(gate[0]);
        close(gate[1]);
        return rc;
    }
    if (pid == 0) {
        close(gate[1]);
        char byte;
        ssize_t n;
        do {
            n = read(gate[0], &byte, 1);
        } while (n < 0 && errno == EINTR);
        close(gate[0]);
        if (n != 0 || getpgid(0) != getpid())
            _exit(2);
        signals.restore();
        int rc = worker(argc, argv);
        std::cout.flush();
        std::cerr.flush();
        _exit(rc);
    }
    close(gate[0]);
    if (setpgid(pid, pid)) {
        std::perror("tmc: parent setpgid");
        kill(pid, SIGKILL);
        close(gate[1]);
        while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {
        }
        return 2;
    }
    close(gate[1]);

    for (;;) {
        int sig = tmc_budget::interrupted;
        if (sig || steady_clock::now() >= deadline) {
            tmc_budget::stop(pid);
            if (sig)
                return 128 + sig;
            std::cerr << "UNKNOWN timeout (" << timeout_ms << " ms)\n";
            return 124;
        }
        // Retain the PID even on abnormal exit so any remaining descendants can still be stopped.
        siginfo_t info{};
        if (waitid(P_PID, pid, &info, WEXITED | WNOHANG | WNOWAIT) < 0) {
            if (errno == EINTR)
                continue;
            bool child = errno != ECHILD;
            std::perror("tmc: waitid");
            if (child)
                tmc_budget::stop(pid);
            return 2;
        }
        if (info.si_pid == pid) {
            if (info.si_code != CLD_EXITED) {
                std::cerr << "tmc: worker terminated by signal " << info.si_status << '\n';
                tmc_budget::stop(pid);
                return 2;
            }
            int status;
            while (waitpid(pid, &status, 0) < 0)
                if (errno != EINTR)
                    return error("tmc: waitpid");
            return WIFEXITED(status) ? WEXITSTATUS(status) : 2;
        }
        std::this_thread::sleep_for(milliseconds(1));
    }
}
