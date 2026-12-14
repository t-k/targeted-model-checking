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
    std::string prelinked;
    std::string stamp, bound;
    bool stats, shared;
    bool ensureLinked();
    int driver(const std::string &name, std::ostream &out);

  public:
    struct FromBitcode {};
    Program(std::vector<std::string> inputs, std::string identity, std::string limit,
            bool verbose, bool multiple)
        : files(std::move(inputs)), stamp(std::move(identity)), bound(std::move(limit)),
          stats(verbose), shared(multiple) {}
    // Construct a worker-local Program from pre-linked, pre-verified bitcode bytes.
    Program(FromBitcode, std::string linkedBitcode, std::string identity, std::string limit,
            bool verbose, bool multiple)
        : prelinked(std::move(linkedBitcode)), stamp(std::move(identity)), bound(std::move(limit)),
          stats(verbose), shared(multiple) {}
    bool linkToBitcode(std::string &outBitcode);
    int runEntry(const std::string &name, std::ostream &out);
};
}
