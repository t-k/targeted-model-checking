#include "clang_row.hpp"
#include "cprover_contracts.hpp"
#include "ir_entry.hpp"
#include "ir_identity.hpp"
#include "watchdog.hpp"
#include <clang/Driver/Compilation.h>
#include <clang/Driver/Driver.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/TextDiagnosticPrinter.h>
#include "ir_batch.hpp"
#include "verdict_json.hpp"
#include <clang/CodeGen/CodeGenAction.h>
#include <llvm/Support/ThreadPool.h>
#include <llvm/Support/VirtualFileSystem.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/TargetParser/Host.h>
#include <atomic>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

// Let Clang resolve the target, SDK, header search order, and diagnostic options.
// Diagnostics go to a per-unit stream so that parallel translations never interleave their output.
static bool compile(std::vector<const char *> args, bool summary, const std::vector<string> &entries,
                    llvm::raw_ostream &log) {
    auto path = std::filesystem::canonical(args.front()).string();
    clang::DiagnosticOptions opts;
    auto fs = llvm::vfs::getRealFileSystem();
    auto diag = clang::CompilerInstance::createDiagnostics(*fs, opts, new clang::TextDiagnosticPrinter(log, opts));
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
    // Prevent temporary filenames from leaking into bitcode or cache reuse keys.
    if (summary) {
        auto &inputs = inv->getFrontendOpts().Inputs;
        if (inputs.size()!=1 || !inputs.front().isFile())
            return false;
        // Provide a named file visible to sanitizers only for this translation unit.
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
    instance.createDiagnostics(new clang::TextDiagnosticPrinter(log, instance.getDiagnosticOpts()));
    instance.setVerboseOutputStream(log);
    // Use a separate LLVMContext per input without reparsing global command-line options.
    if (inv->getFrontendOpts().ProgramAction!=clang::frontend::EmitBC)
        return false;
    tmc::RowEmitBCAction emit(summary ? std::vector<string>{} : entries);
    return instance.ExecuteAction(emit) && !instance.getDiagnostics().hasErrorOccurred();
}

// Use dedicated outputs per input and per entry point; only the parent publishes to the persistent cache.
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
    tmc_watchdog::Guard watchdog("tmc-clang");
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
    std::vector<string> names;
    for (int i=end; i<argc; i+=2)
        names.emplace_back(argv[i]);
    std::vector<string> diagnostics(units);
    auto translate = [&](int i) {
        auto args = base;
        bool summary = common && i==end-2;
        if (summary)
            args.resize(common);
        args.insert(args.end(), {"-o", argv[i+1], "-x", "c", argv[i]});
        string text;
        llvm::raw_string_ostream log(text);
        log.enable_colors(true); // Emitted only when the driver decided that stderr shows colors.
        bool success = compile(args,summary,names,log);
        diagnostics[(i-start)/2] = ir::presentDiagnostics(text,!success);
        return success;
    };
    // Report in input order regardless of completion order.
    auto report = [&] {
        for (auto &text : diagnostics)
            std::cerr << text;
    };
    if (workers==1) {
        for (int i=start; i<end; i+=2)
            if (!translate(i)) {
                report();
                return 2;
            }
        report();
    } else {
        llvm::StdThreadPool pool(llvm::hardware_concurrency(workers));
        std::vector<std::shared_future<bool>> tasks;
        for (int i=start; i<end; i+=2)
            tasks.push_back(pool.async([&,i] { return translate(i); }));
        pool.wait();
        report();
        for (auto &task : tasks)
            if (!task.get())
                return 2;
    }
    // Keep translation completion order from affecting link order or cache identifiers.
    for (int i=start; i<end; i+=2) {
        identity += digest(read_file(argv[i+1]));
        files.emplace_back(argv[i+1]);
    }
    bool verbose = string_view(argv[2]) == "1";
    size_t entryCount = static_cast<size_t>((argc - end) / 2);
    std::vector<int> statuses(entryCount, -1);
    std::vector<string> outputs(entryCount);
    // Under a global deadline the supervisor may stop this process at any time, so hand over each reply as soon as it
    // is complete. Otherwise replies appear only after every entry finished cleanly.
    const char *progress = getenv(verdict::Journal::variable);
    bool streaming = progress && *progress;
    auto reply = [&](size_t idx) {
        return statuses[idx] == -1 ? outputs[idx] : std::to_string(statuses[idx]) + "\n" + outputs[idx];
    };
    auto stream = [&](size_t idx) {
        if (streaming)
            publish(argv[end + 2 * idx + 1], reply(idx));
    };
    std::vector<size_t> pending;
    for (size_t idx = 0; idx < entryCount; ++idx) {
        const char *entry = argv[end + 2 * idx];
        if (ir::InputProof(identity, entry).known()) {
            if (verbose)
                std::cerr << "clang cached " << entry << '\n';
            outputs[idx] = string("CACHED ") + entry + "\n";
            stream(idx);
        } else {
            pending.push_back(idx);
        }
    }
    bool serialEntries = mode && string_view(mode) == "serial";
    size_t entryWorkers = 1;
    if (!serialEntries && pending.size() >= 2) {
        entryWorkers = std::min<size_t>(pending.size(), std::min<size_t>(ir::workers(pending.size(), false), 4));
        if (const char *env = getenv("TMC_ENTRY_WORKERS"); env && *env) {
            char *tail = nullptr;
            unsigned long parsed = std::strtoul(env, &tail, 10);
            if (tail && *tail == '\0' && parsed >= 1)
                entryWorkers = std::min<size_t>(pending.size(), static_cast<size_t>(parsed));
        }
    }
    if (entryWorkers <= 1) {
        if (!pending.empty()) {
            ir::Program program(std::move(files), stamp, argv[1], verbose, pending.size() > 1);
            for (size_t idx : pending) {
                std::ostringstream text;
                statuses[idx] = program.runEntry(argv[end + 2 * idx], text);
                outputs[idx] = text.str();
                stream(idx);
                if (statuses[idx] == 2)
                    return 2;
            }
        }
    } else {
        std::string linkedBitcode;
        {
            ir::Program linker(std::move(files), stamp, argv[1], verbose, true);
            if (!linker.linkToBitcode(linkedBitcode))
                return 2;
        }
        std::atomic<size_t> next{0};
        std::atomic<bool> fatal{false};
        llvm::StdThreadPool pool(llvm::hardware_concurrency(entryWorkers));
        std::vector<std::shared_future<void>> tasks;
        tasks.reserve(entryWorkers);
        for (size_t w = 0; w < entryWorkers; ++w) {
            tasks.push_back(pool.async([&] {
                ir::Program program(ir::Program::FromBitcode{}, linkedBitcode, stamp, argv[1], verbose, true);
                while (!fatal.load(std::memory_order_relaxed)) {
                    size_t pos = next.fetch_add(1, std::memory_order_relaxed);
                    if (pos >= pending.size())
                        break;
                    size_t idx = pending[pos];
                    std::ostringstream text;
                    int st = program.runEntry(argv[end + 2 * idx], text);
                    statuses[idx] = st;
                    outputs[idx] = text.str();
                    stream(idx);
                    if (st == 2) {
                        fatal.store(true, std::memory_order_relaxed);
                        break;
                    }
                }
            }));
        }
        pool.wait();
        for (auto &task : tasks)
            task.get();
        if (fatal.load(std::memory_order_relaxed))
            return 2;
    }
    for (size_t idx = 0; !streaming && idx < entryCount; ++idx) {
        std::ofstream file(argv[end + 2 * idx + 1], std::ios::binary);
        file.exceptions(std::ios::failbit | std::ios::badbit);
        file << reply(idx);
        file.close();
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << "tmc-clang: " << e.what() << '\n';
    return 2;
}
