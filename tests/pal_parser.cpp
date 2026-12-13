#include "pal_parser.hpp"
#include <cassert>

int main() {
    using pal_contract::Parser;
    using pal_contract::ctype;
    assert(ctype("int8_t")=="signed char" && ctype("uint8_t")=="unsigned char");
    assert(ctype("int16_t")=="short" && ctype("uint16_t")=="unsigned short");
    assert(ctype("int32_t")=="int" && ctype("uint32_t")=="unsigned");
    assert(ctype("int64_t")==(std::is_same_v<long,int64_t> ? "long" : "long long"));
    assert(ctype("uint64_t")==(std::is_same_v<unsigned long,uint64_t> ? "unsigned long" : "unsigned long long"));
    assert(ctype("uint128_t").empty());
    string head = "#include <stdint.h>\n#include \"pal.h\"\nuint32_t f(uint32_t x,uint32_t d)";
    string tail = "_ensures(return == (x/d)){return x/d;}";
    string text = head + "_requires(d!=0u)_requires(d<=16u && (x/d==0u || x>=d))" + tail;
    auto m = Parser(text).parse();
    assert(m.name == "f" && m.parameters == "unsigned x, unsigned d" && m.arguments == "x, d");
    assert(m.conditions.size() == 2 && m.conditions[0] == "d!=0u");
    assert(m.conditions[1] == "d<=16u && (x/d==0u || x>=d)");
    string guards = "__CPROVER_assert(d!=0u, \"f requires 1\"); "
                    "__CPROVER_assert(d<=16u && (x/d==0u || x>=d), \"f requires 2\"); ";
    assert(m.requirements(false)==guards);
    assert(m.requirements(true)=="__CPROVER_assume(d!=0u); __CPROVER_assume(d<=16u && (x/d==0u || x>=d)); ");
    assert(m.function("f",true,true)=="unsigned f(unsigned x, unsigned d) { "+guards+"return x/d; }\n");
    assert(m.function("f",false,true)==m.function("f",true,true));
    assert(m.equivalence().find(m.requirements(true)+"__CPROVER_assert(tmc_original(x, d) == tmc_summary(x, d)")!=string::npos);
    assert(m.equivalence().find("requires")==string::npos);
    for (string bad : {"", "unknown", "d++", "0", "d&&", "d=1u", "d;return x", "x/*x*/d", "f(x,d)"}) {
        bool rejected = false;
        try {
            Parser(head+"_requires("+bad+")"+tail).parse();
        } catch (const runtime_error &) {
            rejected = true;
        }
        assert(rejected);
    }
    auto plain = Parser(head+"_ensures(return == (x)){return x;}").parse();
    assert(plain.requirements(true).empty() && plain.requirements(false).empty());
}
