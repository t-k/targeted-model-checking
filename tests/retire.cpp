// The solver context of an exploration outlives the report of its result. Freeing a large one can take longer than the
// exploration, and a global timeout during that time must not discard a result that is already known.
#include "ir_entry.hpp"
#include "common.hpp"
#include <cassert>
#include <sstream>
#include <z3.h>

static int freed = 0;
// Replaces the library function for the verifier linked into this test.
extern "C" void Z3_API Z3_del_context(Z3_context) { ++freed; }

static const char *source = R"(
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"
@text = private constant [2 x i8] c"x\00"
declare void @__CPROVER_assert(i1, ptr)
declare i32 @missing(i32)
define void @good(i32 %x) {
  %same = icmp eq i32 %x, %x
  call void @__CPROVER_assert(i1 %same, ptr @text)
  ret void
}
define void @bad(i32 %x) {
  %same = icmp eq i32 %x, 7
  call void @__CPROVER_assert(i1 %same, ptr @text)
  ret void
}
define void @open(i32 %x) {
  %y = call i32 @missing(i32 %x)
  ret void
}
)";

int main() {
    Temp unit(".", ".ll");
    unit.write(source);
    {
        ir::Program program({unit.path}, "retire test", "4", false, true);
        const std::pair<const char *, int> entries[] = {{"bad", 10}, {"open", 124}, {"good", 0}, {"bad", 10}, {"good", 0}};
        int explored = 0;
        for (auto &[name, status] : entries) {
            std::ostringstream out;
            assert(program.runEntry(name, out) == status);
            const char *verdict = status == 10 ? "FAIL " : status ? "UNKNOWN " : "PASS ";
            assert(out.str().rfind(verdict + string(name), 0) == 0);
            // Only the explorations before this one are gone, so memory does not pile up either.
            assert(freed == explored++);
        }
    }
    assert(freed == 5);
    std::cout << "Results come before cleanup\n";
}
