#pragma once
#include <unistd.h>
#include <cstdlib>
#include <iostream>

#if defined(__SANITIZE_ADDRESS__)
#define TMC_ADDRESS_SANITIZER 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(leak_sanitizer)
#define TMC_ADDRESS_SANITIZER 1
#endif
#endif

// Freeing the solver terms of a long exploration can take longer than the exploration. Once every result has been
// handed over, end the process and leave its memory to the kernel. Sanitized builds exit normally, so that the leak
// check still runs.
[[noreturn]] inline void exitWithoutCleanup(int code) {
    std::cout.flush();
    std::cerr.flush();
#ifdef TMC_ADDRESS_SANITIZER
    std::exit(code);
#else
    ::_exit(code);
#endif
}
