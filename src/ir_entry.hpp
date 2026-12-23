#pragma once
#include <llvm/IR/Module.h>
#include <iosfwd>
#include <memory>
#include <string>
#include <vector>

namespace ir {
// Used only for batch runs checking the same inputs; symbolic state is not shared across entries.
class Program {
    llvm::LLVMContext context;
    std::unique_ptr<llvm::Module> linked;
    std::vector<std::string> files;
    std::string stamp, bound;
    bool stats, shared;
    bool ensureLinked();
    int driver(const std::string &name, std::ostream &out);

  public:
    Program(std::vector<std::string> inputs, std::string identity, std::string limit,
            bool verbose, bool multiple)
        : files(std::move(inputs)), stamp(std::move(identity)), bound(std::move(limit)),
          stats(verbose), shared(multiple) {}
    // Link and verify all inputs now instead of on the first runEntry call.
    bool link() { return ensureLinked(); }
    int runEntry(const std::string &name, std::ostream &out);
};
}
