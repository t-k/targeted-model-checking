#include "ir_float.hpp"
#include <cassert>
#include <cmath>
#include <cstring>
#include <limits>

template<class Float> void check(z3::context &ctx) {
    using L = std::numeric_limits<Float>;
    using U = std::conditional_t<sizeof(Float)==4, uint32_t, uint64_t>;
    Float values[] = {L::signaling_NaN(), L::quiet_NaN(), -L::infinity(), -L::max(), -L::denorm_min(),
                      Float(-0.0), Float(0.0), L::denorm_min(), L::max(), L::infinity()};
    auto raw = [&](Float n) {
        U u;
        std::memcpy(&u, &n, sizeof(n));
        return ctx.bv_val(uint64_t(u), 8*sizeof(n));
    };
    for (unsigned i = 0; i < 10; ++i) {
        auto a = raw(values[i]);
        auto encoded = ir::fpBits(ir::fp(a));
        z3::solver proof(ctx);
        proof.add(i < 2 ? ir::fpClass(encoded, llvm::fcQNan) != 1 : encoded != a);
        assert(proof.check() == z3::unsat);
        for (unsigned j = 0; j < 10; ++j) {
            assert(ir::concrete(ir::fpClass(a, 1u<<j)) == (i==j));
            auto b = raw(values[j]);
            unsigned relation = std::isunordered(values[i],values[j]) ? 8 :
                                values[i]<values[j] ? 4 : values[i]>values[j] ? 2 : 1;
            for (unsigned p=0; p<16; ++p) {
                auto pred = static_cast<llvm::CmpInst::Predicate>(p);
                auto result = ir::fpCompare(pred,ir::fp(a),ir::fp(b));
                assert(ir::concrete(result) == bool(p & relation));
            }
        }
    }
    for (Float n : {Float(-129),Float(-128.75),Float(-1),Float(-0.25),Float(0),Float(127.5),
                    Float(128),Float(255.75),Float(256),L::infinity(),L::quiet_NaN()}) {
        for (bool sign : {false,true}) {
            bool valid = false;
            auto v = ir::fpCast(sign ? llvm::Instruction::FPToSI : llvm::Instruction::FPToUI,
                                raw(n), 8, [&](auto cond, auto) { valid = cond.simplify().is_true(); });
            auto x = std::trunc(n);
            assert(valid == (sign ? x>=-128 && x<128 : x>=0 && x<256));
            if (valid)
                assert(ir::concrete(v) == static_cast<uint8_t>(static_cast<int>(x)));
        }
    }
}

int main() {
    z3::context ctx;
    check<float>(ctx);
    check<double>(ctx);
}
