#pragma once
#include <llvm/IR/Module.h>
#include <iosfwd>
#include <memory>
#include <string>
#include <vector>

namespace ir {
// 同じ入力列を検査する一括実行だけで使う。各入口の記号状態は共有しない。
class Program {
    llvm::LLVMContext context;
    std::unique_ptr<llvm::Module> linked;
    std::vector<std::string> files;
    std::string stamp, bound;
    bool stats, shared;
    int driver(const std::string &name, std::ostream &out);

  public:
    Program(std::vector<std::string> inputs, std::string identity, std::string limit,
            bool verbose, bool multiple)
        : files(std::move(inputs)), stamp(std::move(identity)), bound(std::move(limit)),
          stats(verbose), shared(multiple) {}
    int runEntry(const std::string &name, std::ostream &out);
};
}
