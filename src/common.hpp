#pragma once
#include <openssl/sha.h>
#include <sys/wait.h>
#include <unistd.h>
#include <cerrno>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace fs = std::filesystem;
using std::runtime_error;
using std::string;
using std::string_view;

inline string digest(string_view data) {
    unsigned char bytes[SHA256_DIGEST_LENGTH];
    if (!SHA256(reinterpret_cast<const unsigned char *>(data.data()), data.size(), bytes))
        throw runtime_error("SHA256");
    string result;
    for (auto b : bytes) {
        result += "0123456789abcdef"[b >> 4];
        result += "0123456789abcdef"[b & 15];
    }
    return result;
}

// Stay an ios_base::failure for callers that treat unreadable files as absent, but name the file.
class OpenError : public std::ios_base::failure {
    string message;

  public:
    explicit OpenError(const fs::path &path)
        : failure("cannot open file"), message("cannot open file: " + path.string()) {}
    const char *what() const noexcept override { return message.c_str(); }
};

inline string read_file(const fs::path &path) {
    std::ifstream in(path, std::ios::binary | std::ios::ate);
    if (!in)
        throw OpenError(path);
    in.exceptions(std::ios::failbit | std::ios::badbit);
    string data(static_cast<size_t>(in.tellg()), 0);
    in.seekg(0);
    in.read(data.data(), data.size());
    return data;
}

struct Temp {
    fs::path path;
    explicit Temp(const fs::path &dir, const string &suffix = "") {
        auto scratch = getenv("TMC_TEMP");
        fs::path base = (scratch && dir == ".tmc") ? fs::path(scratch) : dir;
        string name = (base / ("tmp.XXXXXX" + suffix)).string();
        int fd = mkstemps(name.data(), static_cast<int>(suffix.size()));
        if (fd < 0)
            throw runtime_error("mkstemps: " + name);
        close(fd);
        path = name;
    }
    Temp(const Temp &) = delete;
    ~Temp() {
        if (!path.empty())
            unlink(path.c_str());
    }
    void write(string_view data) {
        std::ofstream out(path, std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.write(data.data(), data.size());
        out.close();
    }
};

// Expose only complete records to readers.
inline void publish(const fs::path &dest, string_view data) {
    Temp tmp(dest.parent_path());
    tmp.write(data);
    fs::rename(tmp.path, dest);
    tmp.path.clear();
}

inline fs::path program(const string &name) {
    if (!getenv("PATH"))
        throw runtime_error("PATH");
    string paths = string(getenv("PATH")) + ":";
    size_t start = 0;
    for (size_t i = 0; i < paths.size(); ++i) {
        if (paths[i] != ':')
            continue;
        fs::path p = fs::path(paths.substr(start, i - start)) / name;
        if (access(p.c_str(), X_OK) == 0 && fs::is_regular_file(p))
            return fs::canonical(p);
        start = i + 1;
    }
    throw runtime_error("missing executable: " + name);
}

struct Streams {
    int in = -1, out = -1;
    fs::path err = {}; // Redirect stderr to this file when set.
};

inline pid_t launch(const std::vector<string> &args, const fs::path &output, const fs::path &input = {}, Streams streams = {}) {
    std::vector<char *> argv;
    for (auto &a : args)
        argv.push_back(const_cast<char *>(a.c_str()));
    argv.push_back(nullptr);
    std::cout.flush();
    auto pid = fork();
    if (pid < 0)
        throw runtime_error("fork");
    if (!pid) {
        if (streams.in >= 0) {
            if (dup2(streams.in, STDIN_FILENO)<0) _exit(126);
        } else if (!input.empty() && !freopen(input.c_str(), "rb", stdin)) _exit(126);
        if (streams.out >= 0) {
            if (dup2(streams.out, STDOUT_FILENO)<0) _exit(126);
        } else if (!freopen(output.c_str(), "wb", stdout))
            _exit(126);
        if (!streams.err.empty() && !freopen(streams.err.c_str(), "wb", stderr))
            _exit(126);
        execv(argv[0], argv.data());
        _exit(127);
    }
    return pid;
}

class Child {
    pid_t pid;
  public:
    Child(const std::vector<string> &args, const fs::path &output, const fs::path &input = {}, Streams streams = {})
        : pid(launch(args, output, input, streams)) {}
    Child(const Child &) = delete;
    Child &operator=(const Child &) = delete;
    ~Child() {
        if (pid > 0)
            while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
    }
    int finish() {
        int status;
        while (waitpid(pid, &status, 0) < 0)
            if (errno != EINTR)
                throw runtime_error("waitpid");
        pid = -1;
        return WIFEXITED(status) ? WEXITSTATUS(status) : 125;
    }
};

inline int run(const std::vector<string> &args, const fs::path &output, const fs::path &input = {}) {
    return Child(args, output, input).finish();
}
