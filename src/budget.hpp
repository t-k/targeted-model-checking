#pragma once
#include <fcntl.h>
#include <poll.h>
#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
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

struct FdPair {
    int fd[2] = {-1, -1};
    void closeRead() {
        if (fd[0] >= 0) {
            ::close(fd[0]);
            fd[0] = -1;
        }
    }
    void closeWrite() {
        if (fd[1] >= 0) {
            ::close(fd[1]);
            fd[1] = -1;
        }
    }
    ~FdPair() {
        closeRead();
        closeWrite();
    }
};

inline void reapDescendants(pid_t worker) {
#ifdef __linux__
    // Reap adopted grandchildren even in containers where PID 1 does not reap zombies.
    for (;;) {
        pid_t r = waitpid(-worker, nullptr, 0);
        if (r < 0 && errno == EINTR)
            continue;
        if (r <= 0)
            break;
    }
#else
    (void)worker;
#endif
}

inline void stop(pid_t worker) {
    // Reaping hasn't happened yet so the PID cannot be reused; stop only its dedicated process group.
    kill(-worker, SIGTERM);
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
    if (kill(-worker, 0) == 0)
        kill(-worker, SIGKILL);
    while (waitpid(worker, nullptr, 0) < 0 && errno == EINTR) {
    }
    reapDescendants(worker);
}

[[noreturn]] inline void runGuardian(int lifeFd, pid_t workerGroup) {
    // Ignore SIGTERM from the start so guardian survives supervisor's SIGTERM->50ms grace window
    // and can still SIGKILL the worker group if supervisor itself is SIGKILLed mid-shutdown.
    // Supervisor's final SIGKILL (or SupReapNormal's SIGKILL) always terminates guardian.
    struct sigaction ign{};
    ign.sa_handler = SIG_IGN;
    sigemptyset(&ign.sa_mask);
    sigaction(SIGTERM, &ign, nullptr);

    struct pollfd pfd{};
    pfd.fd = lifeFd;
    pfd.events = POLLIN;
    for (;;) {
        int rc = ::poll(&pfd, 1, -1);
        if (rc < 0 && errno == EINTR)
            continue;
        break;
    }
    // Supervisor died (e.g., SIGKILL): terminate the entire worker process group, including ourselves.
    kill(-workerGroup, SIGTERM);
    struct timespec wait{0, 50000000L}; // 50ms
    ::nanosleep(&wait, nullptr);
    kill(-workerGroup, SIGKILL);
    _exit(128 + SIGTERM);
}

inline void writeStderrSafe(const std::string &msg) {
    struct sigaction prev{};
    struct sigaction ign{};
    ign.sa_handler = SIG_IGN;
    sigemptyset(&ign.sa_mask);
    bool changed = (::sigaction(SIGPIPE, &ign, &prev) == 0);
    struct pollfd pfd{};
    pfd.fd = STDERR_FILENO;
    pfd.events = POLLOUT;
    int rc = ::poll(&pfd, 1, 0);
    if (rc > 0 && (pfd.revents & POLLOUT) && !(pfd.revents & (POLLERR | POLLHUP | POLLNVAL))) {
        ssize_t written = ::write(STDERR_FILENO, msg.data(), msg.size());
        (void)written;
    }
    if (changed)
        ::sigaction(SIGPIPE, &prev, nullptr);
}
} // namespace tmc_budget

inline int supervised(unsigned timeout_ms, int argc, char **argv, int (*worker)(int, char **), bool isolate = false,
                      bool *timedOut = nullptr) {
    if (!timeout_ms && !isolate)
        return worker(argc, argv);
    using namespace std::chrono;
    const bool hasDeadline = timeout_ms > 0;
    auto deadline = hasDeadline ? steady_clock::now() + milliseconds(timeout_ms) : steady_clock::time_point::max();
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
    // Lifetime pipe: supervisor holds the write end (CLOEXEC); descendants inherit the read end.
    // Any death of supervisor (including SIGKILL) closes the write end and wakes guardian/helpers via EOF,
    // without relying on numeric PIDs or risking PID reuse.
    tmc_budget::FdPair life;
    if (pipe(life.fd))
        return error("tmc: lifetime pipe");
    if (life.fd[0] <= 2) {
        int moved = ::fcntl(life.fd[0], F_DUPFD, 3);
        if (moved < 0)
            return error("tmc: lifetime dup");
        ::close(life.fd[0]);
        life.fd[0] = moved;
    }
    if (::fcntl(life.fd[1], F_SETFD, FD_CLOEXEC) < 0)
        return error("tmc: lifetime cloexec");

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
        life.closeWrite();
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
        pid_t selfGroup = getpid();
        // Set SIG_IGN for SIGTERM before fork() so guardian inherits it atomically from birth
        // with zero scheduling race window before worker starts spawning children.
        struct sigaction prevTerm{};
        struct sigaction ignTerm{};
        ignTerm.sa_handler = SIG_IGN;
        sigemptyset(&ignTerm.sa_mask);
        bool termSaved = (sigaction(SIGTERM, &ignTerm, &prevTerm) == 0);
        pid_t guardian = fork();
        if (guardian < 0)
            _exit(2);
        if (guardian == 0)
            tmc_budget::runGuardian(life.fd[0], selfGroup);
        if (termSaved)
            sigaction(SIGTERM, &prevTerm, nullptr);
        std::string lifeFdStr = std::to_string(life.fd[0]);
        if (setenv("TMC_LIFETIME_FD", lifeFdStr.c_str(), 1) != 0)
            _exit(2);
        int rc = worker(argc, argv);
        std::cout.flush();
        std::cerr.flush();
        _exit(rc);
    }
    life.closeRead();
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
        if (sig || (hasDeadline && steady_clock::now() >= deadline)) {
            tmc_budget::stop(pid);
            if (sig)
                return 128 + sig;
            if (timedOut)
                *timedOut = true;
            tmc_budget::writeStderrSafe("UNKNOWN timeout (" + std::to_string(timeout_ms) + " ms)\n");
            return 124;
        }
        // Retain the PID even on abnormal exit so any remaining descendants can still be stopped.
        siginfo_t info{};
        if (waitid(P_PID, pid, &info, WEXITED | WNOHANG | WNOWAIT) < 0) {
            if (errno == EINTR)
                continue;
            bool child = errno != ECHILD;
            if (child)
                tmc_budget::stop(pid);
            std::perror("tmc: waitid");
            return 2;
        }
        if (info.si_pid == pid) {
            if (info.si_code != CLD_EXITED) {
                int sigStatus = info.si_status;
                tmc_budget::stop(pid);
                tmc_budget::writeStderrSafe("tmc: worker terminated by signal " + std::to_string(sigStatus) + "\n");
                return 2;
            }
            // Worker has already finished and reaped legitimate children; force-stop any lingering
            // descendants (including those ignoring SIGTERM) before reaping the leader PID.
            kill(-pid, SIGKILL);
            int status;
            while (waitpid(pid, &status, 0) < 0)
                if (errno != EINTR)
                    return error("tmc: waitpid");
            tmc_budget::reapDescendants(pid);
            return WIFEXITED(status) ? WEXITSTATUS(status) : 2;
        }
        std::this_thread::sleep_for(milliseconds(1));
    }
}
