#pragma once
#include <llvm/IR/Module.h>
#include <iosfwd>
#include <map>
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
    // The units that define a function, by the name it has in their source. Linking keeps one external definition and
    // gives a local function another name as soon as that one is taken, so names alone could swap the two.
    struct Definitions {
        unsigned count = 0;
        bool local = false, first = false; // Whether any of them is local, and whether the first file has one.
        std::string linkedName;            // The new name of a local definition in the first file.
    };
    std::map<std::string, Definitions> definitions;
    // The state of the last exploration. Freeing its solver terms can take longer than the exploration itself, so it
    // stays until the caller has handed over the result and asks for another entry or ends.
    std::shared_ptr<void> retired;
    bool ensureLinked();
    llvm::Function *findEntry(llvm::Module &module, const std::string &name) const;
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
