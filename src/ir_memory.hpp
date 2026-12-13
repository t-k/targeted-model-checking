#pragma once
#include <z3++.h>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace ir {
inline void need(bool b, const std::string &reason) {
    if (!b)
        throw std::domain_error(reason);
}
inline unsigned width(const z3::expr &x) { return x.get_sort().bv_size(); }
inline z3::expr resize(const z3::expr &x, unsigned n, bool sign = false) {
    auto w = width(x);
    if (w == n)
        return x;
    if (w > n)
        return x.extract(n - 1, 0);
    return sign ? z3::sext(x, n - w) : z3::zext(x, n - w);
}
inline z3::expr bit(const z3::expr &cond) {
    return z3::ite(cond, cond.ctx().bv_val(1, 1), cond.ctx().bv_val(0, 1));
}
inline uint64_t concrete(const z3::expr &x) {
    uint64_t n;
    need(x.simplify().is_numeral_u64(n), "symbolic size");
    return n;
}

enum class Storage { Global, Stack, Heap };
struct Object {
    z3::expr size, live, bytes;
    Storage storage;
    unsigned alignment;
    bool readonly;
};

// 上位32ビットを再利用しない領域番号、下位32ビットをバイト位置とする。
// 読み書きの前に領域の生存、幅、書込み権限、アラインメントを検証する。
class Memory {
    std::vector<Object> objects;
    static z3::expr id(const z3::expr &p) { return p.extract(63, 32).simplify(); }
    static z3::expr offset(const z3::expr &p) { return p.extract(31, 0).simplify(); }

    template <class F> void each(const z3::expr &p, F f) const {
        auto obj = id(p);
        uint64_t number;
        if (obj.is_numeral_u64(number)) {
            if (number && number <= objects.size())
                f(number - 1, p.ctx().bool_val(true));
            return;
        }
        for (unsigned i = 0; i < objects.size(); ++i)
            f(i, obj == p.ctx().bv_val(i + 1, 32));
    }

  public:
    z3::expr allocate(const z3::expr &size, Storage kind, unsigned alignment, bool zero = false) {
        auto &ctx = size.ctx();
        need(objects.size() < 65536, "object budget");
        auto address = ctx.bv_sort(32);
        auto data = zero ? z3::const_array(address, ctx.bv_val(0, 8))
                         : ctx.constant(("@bytes." + std::to_string(objects.size())).c_str(),
                                        ctx.array_sort(address, ctx.bv_sort(8)));
        objects.push_back({resize(size, 64), ctx.bool_val(true), data, kind, alignment, false});
        return ctx.bv_val(uint64_t(objects.size()) << 32, 64);
    }
    Object &object(const z3::expr &base) {
        auto n = concrete(base);
        need(!(n & UINT32_MAX) && n >> 32 && (n >> 32) <= objects.size(), "expected allocation base");
        return objects.at((n >> 32) - 1);
    }
    z3::expr valid(const z3::expr &p, unsigned bytes, unsigned align, bool write) const {
        auto &c = p.ctx();
        auto ok = c.bool_val(false);
        auto off = resize(offset(p), 64);
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            if (write && o.readonly)
                return;
            auto allowed = match && o.live && z3::ule(off + c.bv_val(bytes, 64), o.size);
            if (align > 1)
                allowed = allowed && (off & c.bv_val(align - 1, 64)) == 0;
            if (align > o.alignment)
                allowed = c.bool_val(false);
            ok = ok || allowed;
        });
        return ok.simplify();
    }
    z3::expr freeable(const z3::expr &p) const {
        auto ok = p == 0;
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            if (o.storage == Storage::Heap)
                ok = ok || (match && o.live && offset(p) == 0);
        });
        return ok.simplify();
    }
    void release(const z3::expr &p) {
        each(p, [&](unsigned i, const z3::expr &match) {
            objects[i].live = (objects[i].live && !match).simplify();
        });
    }
    // 大きな添字が下位ビットへの切り詰めで有効になるのを防ぐ。
    template <class Check>
    z3::expr advance(const z3::expr &p, const z3::expr &delta, Check check) const {
        auto sum = resize(offset(p), 128) + delta;
        auto &c = p.ctx();
        check(z3::ule(sum, c.bv_val(UINT32_MAX, 128)), "pointer offset overflow");
        auto q = z3::concat(id(p), resize(sum, 32)).simplify();
        check(valid(q, 0, 1, false), "pointer outside object");
        return q;
    }
    z3::expr read(const z3::expr &p, unsigned count) const {
        need(count > 0 && count <= 16, "load width");
        auto &ctx = p.ctx();
        auto pos = offset(p);
        auto result = ctx.bv_val(0, count * 8);
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &data = objects[i].bytes;
            auto value = z3::select(data, pos);
            for (unsigned j = 1; j < count; ++j)
                value = z3::concat(z3::select(data, pos + ctx.bv_val(j, 32)), value);
            result = z3::ite(match, value, result);
        });
        return result.simplify();
    }
    void write(const z3::expr &p, const z3::expr &value) {
        auto pos = offset(p);
        auto n = (width(value) + 7) / 8;
        auto bits = resize(value, n * 8);
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &data = objects[i].bytes;
            auto updated = data;
            for (unsigned j = 0; j < n; ++j)
                updated = z3::store(updated, (pos + p.ctx().bv_val(j, 32)).simplify(),
                                    bits.extract(j * 8 + 7, j * 8).simplify());
            data = match.is_true() ? updated : z3::ite(match, updated, data);
        });
    }
};
} // namespace ir
