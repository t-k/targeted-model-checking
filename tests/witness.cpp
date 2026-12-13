#include "ir_witness.hpp"
#include <cassert>
#include <fstream>
#include <iostream>

int main(int argc, char **argv) {
    assert(argc == 2);
    std::ifstream input(argv[1]);
    std::string width, slice, guard, header;
    std::getline(input, header);
    z3::context c;
    unsigned rows = 0;
    while (input >> width >> slice >> guard) {
        unsigned bits = width == "byte" ? 8 : width == "word" ? 32 : 64;
        unsigned lo = slice == "top" ? bits-3 : slice == "middle" ? 2 : 0;
        unsigned hi = slice == "middle" ? 5 : bits-1;
        auto x = c.bv_const("x", bits);
        auto field = x.extract(hi,lo);
        auto condition = field == (guard == "zero" ? 0 : guard == "interior" ? 1 : -1);
        if (guard == "excluded")
            condition = condition && field != -1;
        auto model = ir::endpointModel(condition, {{"x",x}});
        assert(bool(model) == (guard == "zero" || guard == "ones"));
        z3::solver reference(c);
        reference.add(condition);
        if (model) {
            auto value = model->eval(x);
            assert(value.get_numeral_uint64() == (guard == "zero" ? 0 :
                   ((UINT64_MAX >> (63-hi+lo)) << lo)));
            reference.add(x == value);
        }
        assert(reference.check() == (guard == "excluded" ? z3::unsat : z3::sat));
        ++rows;
    }
    auto x = c.bv_const("x", 32), y = c.bv_const("y", 32);
    auto both = x.extract(1,0) == 3 && x.extract(31,31) == 1 && y == -1;
    auto model = ir::endpointModel(both, {{"x",x},{"y",y}});
    assert(model && model->eval(both).is_true());
    assert(model->eval(x).get_numeral_uint64() == 0x80000003u);
    assert(!ir::endpointModel(both, {{"x",x}}));
    auto big = c.bv_const("big",128);
    assert(!ir::endpointModel(big == 0, {{"big",big}}));
    auto over = c.bv_const("over",65);
    assert(!ir::endpointModel(over == 0, {{"over",over}}));
    std::map<std::string,z3::expr> vars;
    for (unsigned i=0;i<9;++i) {
        auto name = "v" + std::to_string(i);
        vars.emplace(name,c.bv_const(name.c_str(),32));
        assert(bool(ir::endpointModel(vars.begin()->second == 0,vars)) == (i < 8));
    }
    // Share the same comparison: 4094 conjunction edges plus 2 comparison edges reach the limit.
    z3::expr_vector terms(c);
    auto zero = x == 0;
    for (unsigned i=0;i<4094;++i)
        terms.push_back(zero);
    assert(ir::endpointModel(z3::mk_and(terms), {{"x",x}}));
    terms.push_back(zero);
    assert(!ir::endpointModel(z3::mk_and(terms), {{"x",x}}));
    assert(rows);
    std::cout << "Endpoint witnesses passed " << rows << " rows\n";
}
