#include "ir_entry.hpp"
#include <iostream>

int main(int argc, char **argv) {
    return ir::runEntry(argc, argv, std::cout);
}
