#include "ir_entry.hpp"
#include "ir_identity.hpp"
#include "process_exit.hpp"
#include "watchdog.hpp"

int main(int argc, char **argv) try {
    if (argc < 5)
        return 2;
    tmc_watchdog::Guard watchdog("tmc-ir");
    ir::Program program({argv+4,argv+argc},ir::engineStamp(argv[0],argv[1]),argv[1],
                        string_view(argv[2])=="1",false);
    exitWithoutCleanup(program.runEntry(argv[3],std::cout));
} catch (const std::exception &e) {
    std::cerr << "tmc-ir: " << e.what() << '\n';
    return 2;
}
