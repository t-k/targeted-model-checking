#include "clang_row.hpp"
#include "ir_entry.hpp"
#include "ir_identity.hpp"
#include <clang/Driver/Compilation.h>
#include <clang/Driver/Driver.h>
#include <clang/Frontend/CompilerInstance.h>
#include "ir_batch.hpp"
#include <clang/CodeGen/CodeGenAction.h>
#include <llvm/Support/ThreadPool.h>
#include <llvm/Support/VirtualFileSystem.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/TargetParser/Host.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

// Clang自身にターゲット、SDK、ヘッダ探索順と診断オプションを解決させる。
static bool compile(std::vector<const char *> args, bool summary) {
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
    // 使い捨てのファイル名がビットコードや再利用のキーに残らないようにする。
    if (summary) {
        auto &inputs = inv->getFrontendOpts().Inputs;
        if (inputs.size()!=1 || !inputs.front().isFile())
            return false;
        // サニタイザーが参照できる名前付きのファイルを、この翻訳単位だけに用意する。
        constexpr auto name = "/__tmc_virtual__/pal.c";
        auto memory = llvm::makeIntrusiveRefCnt<llvm::vfs::InMemoryFileSystem>();
        if (!memory->addFile(name,0,llvm::MemoryBuffer::getMemBufferCopy(read_file(args.back()),name)))
            return false;
        auto overlay = llvm::makeIntrusiveRefCnt<llvm::vfs::OverlayFileSystem>(fs);
        overlay->pushOverlay(memory);
        fs = overlay;
        inputs.front() = clang::FrontendInputFile(name,inputs.front().getKind());
        inv->getCodeGenOpts().MainFileName = "pal.c";
    }
    clang::CompilerInstance instance(inv);
    instance.createVirtualFileSystem(fs);
    instance.createDiagnostics();
    // コマンドラインのグローバル設定を再解析せず、各入力に別のLLVMContextを使う。
    if (inv->getFrontendOpts().ProgramAction!=clang::frontend::EmitBC)
        return false;
    tmc::RowEmitBCAction emit;
    return instance.ExecuteAction(emit) && !instance.getDiagnostics().hasErrorOccurred();
}

// 各入力と各入口に専用の出力先を使う。永続キャッシュへの公開は親だけが行う。
int main(int argc, char **argv) try {
    if (argc < 10)
        return 2;
    string counts = argv[3];
    size_t common = 0;
    if (counts.rfind("pal:",0)==0) {
        auto split = counts.find(':',4);
        if (split==string::npos)
            return 2;
        common = std::stoul(counts.substr(4,split-4));
        if (!common)
            return 2;
        counts.erase(0,split+1);
    }
    auto opts = std::stoul(counts), units = std::stoul(argv[4]);
    if (common>opts || (common && units<2))
        return 2;
    if (!opts || !units || opts > unsigned(argc-5) || units > (argc-5-opts)/2)
        return 2;
    int start = 5+opts, end = start+2*units;
    if (end == argc || (argc-end)%2)
        return 2;
    llvm::InitializeNativeTarget();
    llvm::InitializeNativeTargetAsmPrinter();
    std::vector<string> files;
    auto stamp = ir::engineStamp(argv[0],argv[1]);
    auto identity = ir::inputPrefix(stamp);
    std::vector<const char *> base(argv+5,argv+start);
    string sdk;
    if (argv[4][0]=='+') {
        sdk = ir::sdkPath(string(std::istreambuf_iterator<char>(std::cin),{}));
        auto flag = std::find_if(base.begin(),base.end(),[](const char *arg) {
            return string_view(arg)=="-isysroot";
        });
        if (sdk.empty() || flag==base.end() || ++flag==base.end() || **flag)
            return 2;
        *flag = sdk.c_str();
        if (string_view(argv[2])=="1")
            std::cerr << "parallel sdk\n";
    }
    auto mode = getenv("TMC_CLANG");
    auto workers = ir::workers(units,mode && string_view(mode)=="serial");
    if (string_view(argv[2])=="1")
        std::cerr << "clang workers=" << workers << '\n';
    auto translate = [&](int i) {
        auto args = base;
        bool summary = common && i==end-2;
        if (summary)
            args.resize(common);
        args.insert(args.end(), {"-o", argv[i+1], "-x", "c", argv[i]});
        return compile(args,summary);
    };
    if (workers==1) {
        for (int i=start; i<end; i+=2)
            if (!translate(i))
                return 2;
    } else {
        llvm::StdThreadPool pool(llvm::hardware_concurrency(workers));
        std::vector<std::shared_future<bool>> tasks;
        for (int i=start; i<end; i+=2)
            tasks.push_back(pool.async([&,i] { return translate(i); }));
        pool.wait();
        for (auto &task : tasks)
            if (!task.get())
                return 2;
    }
    // 翻訳の完了順はリンク順やキャッシュの識別子に影響させない。
    for (int i=start; i<end; i+=2) {
        identity += digest(read_file(argv[i+1]));
        files.emplace_back(argv[i+1]);
    }
    ir::Program program(std::move(files),stamp,argv[1],string_view(argv[2])=="1",argc-end>2);
    for (int i=end; i<argc; i+=2) {
        std::ofstream report(argv[i+1],std::ios::binary);
        report.exceptions(std::ios::failbit | std::ios::badbit);
        if (ir::InputProof(identity, argv[i]).known()) {
            if (string_view(argv[2])=="1")
                std::cerr << "clang cached " << argv[i] << '\n';
            report << "CACHED " << argv[i] << '\n';
        } else {
            std::ostringstream text;
            int status = program.runEntry(argv[i],text);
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
