#include "contract.hpp"
#include <algorithm>
#include <cctype>

static void usage() {
    std::cerr << "usage: tmc [--full] [--pal MODULE.c] [--unwind N] FILE.c [FUNCTION ...]\n";
}

int main(int argc, char **argv) try {
    bool full = false;
    fs::path module;
    string bound = "8";
    int i = 1;
    while (i < argc && argv[i][0] == '-') {
        string option = argv[i++];
        if (option == "--full") full = true;
        else if (option == "--pal" && i < argc) module = argv[i++];
        else if (option == "--unwind" && i < argc) bound = argv[i++];
        else { usage(); return option == "--help" ? 0 : 2; }
    }
    if (i == argc || bound.empty() || bound.size() > 9 || bound[0] == '0' ||
        bound.find_first_not_of("0123456789") != string::npos) {
        usage();
        return 2;
    }
    fs::path src = argv[i++];
    if (src.extension() != ".c") throw runtime_error("expected .c input");
    std::vector<string> entries(argv+i, argv+argc);
    if (entries.empty()) entries.push_back("main");
    for (auto &name : entries)
        if (name.empty() || !std::all_of(name.begin(), name.end(), [](unsigned char c) {
            return std::isalnum(c) || c == '_';
        })) throw runtime_error("invalid entry point");

    auto cbmc = program("cbmc");
    fs::create_directories(".tmc");
    Temp snapshot(".tmc", ".i"), log(".tmc");
    if (run({cbmc, "--verbosity", "0", "--preprocess", src}, snapshot.path))
        throw runtime_error("preprocessing failed");
    string data = read_file(snapshot.path);
    if (data.empty() || data[0] != '#') throw runtime_error("unexpected preprocessor output");

    auto self = string(argv[0]).find('/') == string::npos ? program(argv[0]) : fs::canonical(argv[0]);
    Temp linked(".tmc", ".i");
    string library;
    if (!module.empty()) {
        library = contract(module, full, self.parent_path());
        linked.write(library);
    }
    string base;
    fs::path sat;
    if (!full) {
        sat = self.parent_path() / "tmc-sat";
        base = "tmc1" + digest(read_file(self)) + digest(read_file(cbmc)) +
               digest(read_file(sat)) + digest(read_file(program("cadical"))) +
               digest(data) + digest(library) + digest(bound);
    }

    int status = 0;
    for (auto &entry : entries) {
        auto key = digest(base + entry);
        auto file = fs::path(".tmc") / (key + ".ok");
        auto marker = digest("success:" + key);
        if (!full && fs::exists(file) && read_file(file) == marker) {
            std::cout << "HIT " << entry << '\n';
            continue;
        }
        std::vector<string> cmd{cbmc, snapshot.path, "--function", entry, "--unwind", bound,
                                "--unwinding-assertions", "--slice-formula", "--trace"};
        if (!module.empty()) cmd.push_back(linked.path);
        if (!full) {
            if (setenv("TMC_SLOT", (fs::absolute(src).string() + ":" + entry).c_str(), 1))
                throw runtime_error("setenv");
            cmd.insert(cmd.end(), {"--external-sat-solver", sat});
        }
        int rc = run(cmd, log.path);
        string report = read_file(log.path);
        if (rc == 0 && report.find("VERIFICATION SUCCESSFUL") != string::npos) {
            if (!full) publish(file, marker);
            std::cout << "PASS " << entry << '\n';
        } else {
            bool failure = rc == 10 && report.find("VERIFICATION FAILED") != string::npos;
            std::cout << (failure ? "FAIL " : "ERROR ") << entry << '\n' << report;
            if (!failure) return 2;
            status = 10;
        }
    }
    return status;
} catch (const std::exception &e) {
    std::cerr << "tmc: " << e.what() << '\n';
    return 2;
}
