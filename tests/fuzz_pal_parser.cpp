#include "pal_parser.hpp"
#include <cstddef>
#include <cstdint>
#include <string>

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size > 4096)
        return 0;
    std::string text(reinterpret_cast<const char *>(data), size);
    try {
        auto mod = pal_contract::Parser(text).parse();
        (void)mod.equivalence();
        (void)mod.function(mod.name, true, true);
    } catch (const std::runtime_error &) {
    }
    return 0;
}
