#include "ir_entry.hpp"
#include "ir_identity.hpp"
#include <clang/Driver/Compilation.h>
#include <clang/Driver/Driver.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/FrontendTool/Utils.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/TargetParser/Host.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

// Clang自身にターゲット、SDK、ヘッダ探索順と診断オプションを解決させる。
static bool compile(std::vector<const char *> args) {
    auto path = std::filesystem::canonical(args.front()).string();
    clang::DiagnosticOptions opts;
    auto fs = llvm::vfs::getRealFileSystem();
    auto diag = clang::CompilerInstance::createDiagnostics(*fs, opts);
    clang::driver::Driver driver(path, llvm::sys::getDefaultTargetTriple(), *diag);
    std::unique_ptr<clang::driver::Compilation> jobs(driver.BuildCompilation(args));
    if (!jobs || diag->hasErrorOccurred() || jobs->getJobs().size() != 1)
        return false;
    auto &cmd = *jobs->getJobs().begin();
    llvm::ArrayRef<const char *> flags = cmd.getArguments();
    if (flags.empty() || llvm::StringRef(flags.front()) != "-cc1")
        return false;
    auto inv = std::make_shared<clang::CompilerInvocation>();
    if (!clang::CompilerInvocation::CreateFromArgs(*inv, flags.drop_front(), *diag, path.c_str()))
        return false;
    inv->getFrontendOpts().DisableFree = false;
    clang::CompilerInstance instance(inv);
    instance.createVirtualFileSystem();
    instance.createDiagnostics();
    return clang::ExecuteCompilerInvocation(&instance) && !instance.getDiagnostics().hasErrorOccurred();
}

// 各入力と各入口に専用の出力先を使う。永続キャッシュへの公開は親だけが行う。
int main(int argc, char **argv) try {
    if (argc < 10)
        return 2;
    auto opts = std::stoul(argv[3]), units = std::stoul(argv[4]);
    if (!opts || !units || opts > unsigned(argc-5) || units > (argc-5-opts)/2)
        return 2;
    int start = 5+opts, end = start+2*units;
    if (end == argc || (argc-end)%2)
        return 2;
    llvm::InitializeNativeTarget();
    llvm::InitializeNativeTargetAsmPrinter();
    std::vector<char *> check{argv[0], argv[1], argv[2], nullptr};
    auto identity = ir::inputPrefix(argv[0],argv[1]);
    for (int i=start; i<end; i+=2) {
        std::vector<const char *> args(argv+5, argv+start);
        args.insert(args.end(), {"-o", argv[i+1], "-x", "c", argv[i]});
        if (!compile(args))
            return 2;
        identity += digest(read_file(argv[i+1]));
        check.push_back(argv[i+1]);
    }
    for (int i=end; i<argc; i+=2) {
        check[3] = argv[i];
        std::ofstream report(argv[i+1],std::ios::binary);
        report.exceptions(std::ios::failbit | std::ios::badbit);
        if (ir::InputProof(identity, argv[i]).known()) {
            if (string_view(argv[2])=="1")
                std::cerr << "clang cached " << argv[i] << '\n';
            report << "CACHED " << argv[i] << '\n';
        } else {
            std::ostringstream text;
            int status = ir::runEntry(check.size(), check.data(), text);
            if (status == 2)
                return 2;
            report << status << '\n' << text.str();
        }
        report.close();
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << "tmc-clang: " << e.what() << '\n';
    return 2;
}
