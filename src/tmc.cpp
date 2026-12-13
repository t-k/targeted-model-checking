#include "contract.hpp"
#include "native.hpp"
#include "budget.hpp"
#include <algorithm>
#include <cctype>

static void usage() {
    std::cerr << "usage: tmc [--timeout-ms N] [--engine auto|native|cbmc] [--stats] [--induct] [--full] [--pal MODULE.c] [--unwind N] FILE.c [FUNCTION ...]\n";
}

static int worker(int argc, char **argv) try {
    string engine="auto";
    bool stats=false, induct=false;
    bool full = false;
    std::vector<fs::path> modules;
    string bound = "8";
    int i = 1;
    while (i < argc && argv[i][0] == '-') {
        string option = argv[i++];
        if (option == "--full") full = true;
        else if (option == "--pal" && i < argc) modules.emplace_back(argv[i++]);
        else if (option == "--stats") stats=true;
        else if (option == "--induct") induct=true;
        else if (option == "--engine" && i<argc) engine=argv[i++];
        else if (option == "--timeout-ms" && i<argc) ++i;
        else if (option == "--cbmc" && (i==2 || (i==4 && string(argv[1])=="--timeout-ms"))) {
            string path=program("cbmc");
            argv[i-1]=path.data();
            execv(path.c_str(),argv+i-1);
            throw runtime_error("cannot execute cbmc");
        }
        else if (option == "--unwind" && i < argc) bound = argv[i++];
        else { usage(); return option == "--help" ? 0 : 2; }
    }
    if ((engine!="auto" && engine!="native" && engine!="cbmc") ||
        (full && engine=="native") || i == argc || bound.empty() || bound.size() > 9 || bound[0] == '0' ||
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

    auto self = string(argv[0]).find('/') == string::npos ? program(argv[0]) : fs::canonical(argv[0]);
    fs::create_directories(".tmc");
    if (!full && engine!="cbmc" && modules.empty()) {
        try {
            return native::check(read_file(src),entries,std::stoul(bound),induct,stats,self);
        } catch (const native::Unsupported &) {
            if (stats) std::cerr<<"native: unsupported translation unit or inconclusive solver\n";
        }
    }
    if (engine=="native") {
        std::cerr<<"UNKNOWN native\n";
        return 124;
    }
    if (stats || induct) std::cerr<<"cbmc: bounded verification, unwind="<<bound<<'\n';
    auto cbmc = program("cbmc");
    Temp snapshot(".tmc", ".i"), log(".tmc");
    if (run({cbmc, "--verbosity", "0", "--preprocess", src}, snapshot.path))
        throw runtime_error("preprocessing failed");
    string data = read_file(snapshot.path);
    if (data.empty() || data[0] != '#') throw runtime_error("unexpected preprocessor output");


    Temp linked(".tmc", ".i");
    string library;
    if (!modules.empty()) {
        for (auto &module:modules) library += contract(module, full, self.parent_path())+"\n";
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
        if (!modules.empty()) cmd.push_back(linked.path);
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

int main(int argc,char **argv) {
    unsigned timeout=0;
    for (int i=1;i<argc && argv[i][0]=='-';++i) {
        string opt=argv[i];
        if (opt=="--cbmc") break;
        if (opt=="--engine" || opt=="--pal" || opt=="--unwind") { ++i; continue; }
        if (opt!="--timeout-ms") continue;
        if (++i>=argc) { usage(); return 2; }
        string value=argv[i];
        if (value.empty() || value.size()>9 || value[0]=='0' ||
            value.find_first_not_of("0123456789")!=string::npos || timeout) {
            usage(); return 2;
        }
        timeout=std::stoul(value);
    }
    return supervised(timeout,argc,argv,worker);
}
