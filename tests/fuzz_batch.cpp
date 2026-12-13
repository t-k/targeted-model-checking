#include "ir_batch.hpp"
#include "ir_identity.hpp"
#include <cstddef>
#include <cstdint>
#include <string>

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size > 4096)
        return 0;
    std::string text(reinterpret_cast<const char *>(data), size);
    size_t split = size ? (data[0] % (size + 1)) : 0;
    std::string entry = text.substr(0, split);
    std::string reply = text.substr(split);
    (void)ir::batchCode(reply, entry);
    (void)ir::sdkPath(text);
    return 0;
}
