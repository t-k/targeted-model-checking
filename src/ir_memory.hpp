#pragma once
#include "env.hpp"
#include "ir_forward.hpp"
#include <algorithm>
#include <array>
#include <memory>
#include <optional>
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

// Unconditional writes whose bytes are still current, oldest first. Entries never share a byte, so a later write to
// another field keeps them, and a load that matches one exactly needs no array select.
class RecentWrites {
  public:
    struct Write {
        z3::expr offset, value;
        unsigned count;
        bool pointer;
    };
    static constexpr size_t capacity = 8;

  private:
    std::vector<Write> writes;

  public:
    bool empty() const { return writes.empty(); }
    size_t size() const { return writes.size(); }
    void clear() { writes.clear(); }
    // Forget every write that may share a byte with [offset, offset + count).
    void invalidate(const z3::expr &offset, uint64_t count) {
        uint64_t at;
        if (!offset.is_numeral_u64(at) || count > UINT32_MAX || at + count > UINT32_MAX) {
            clear();
            return;
        }
        writes.erase(std::remove_if(writes.begin(), writes.end(), [&](const Write &w) {
            uint64_t other;
            return !w.offset.is_numeral_u64(other) || !TmcCore_separate(at, count, other, w.count);
        }), writes.end());
    }
    void add(Write write) {
        invalidate(write.offset, write.count);
        // Nothing can later invalidate a write that reaches past the offset range, so never record one.
        uint64_t at;
        if (write.offset.is_numeral_u64(at) && at + write.count > UINT32_MAX)
            return;
        if (writes.size() == capacity)
            writes.erase(writes.begin());
        writes.push_back(std::move(write));
    }
    const Write *find(const z3::expr &offset, unsigned count, bool pointer) const {
        for (auto it = writes.rbegin(); it != writes.rend(); ++it)
            if (canForward(z3::eq(it->offset, offset), it->count, count, it->pointer, pointer))
                return &*it;
        return nullptr;
    }
    // Keep only locations that both paths wrote with the same shape.
    void merge(const z3::expr &condition, const RecentWrites &yes) {
        std::vector<Write> kept;
        for (auto &w : writes) {
            auto *other = yes.find(w.offset, w.count, w.pointer);
            if (!other)
                continue;
            if (!z3::eq(w.value, other->value))
                w.value = z3::ite(condition, other->value, w.value);
            kept.push_back(std::move(w));
        }
        writes = std::move(kept);
    }
    // Carry over the writes that a reallocation preserves in full.
    RecentWrites prefix(uint64_t from, uint64_t to) const {
        RecentWrites out;
        for (auto &w : writes) {
            uint64_t at;
            if (w.offset.is_numeral_u64(at) && TmcCore_prefix(from, at + w.count) && TmcCore_prefix(to, at + w.count))
                out.writes.push_back(w);
        }
        return out;
    }
};

// Contents of an initialized constant object. A symbolic index selects through a tree over the offset bits instead of a
// chain of array stores, whose length would otherwise dominate every query that reads the table.
class ConstantImage {
    z3::expr stored, base; // The array this image describes, and the array underneath all of its stores.
    std::vector<std::optional<z3::expr>> data;

    ConstantImage(const z3::expr &bytes, uint64_t size) : stored(bytes), base(bytes), data(size) {}
    z3::expr select(const z3::expr &pos, unsigned count) const {
        auto value = z3::select(base, pos);
        for (unsigned j = 1; j < count; ++j)
            value = z3::concat(z3::select(base, pos + pos.ctx().bv_val(j, 32)), value);
        return value;
    }
    z3::expr leaf(uint64_t at, unsigned count, z3::context &ctx) const {
        auto byte = [&](uint64_t i) {
            return i < data.size() && data[i] ? *data[i] : z3::select(base, ctx.bv_val(i, 32));
        };
        auto value = byte(at);
        for (unsigned j = 1; j < count; ++j)
            value = z3::concat(byte(at + j), value);
        return value.simplify();
    }

  public:
    static constexpr uint64_t maxSize = 4096;

    static std::shared_ptr<const ConstantImage> make(const z3::expr &bytes, const z3::expr &size) {
        uint64_t n;
        if (!size.is_numeral_u64(n) || !n || n > maxSize)
            return nullptr;
        std::shared_ptr<ConstantImage> image(new ConstantImage(bytes, n));
        auto &base = image->base;
        while (base.is_app() && base.decl().decl_kind() == Z3_OP_STORE) {
            uint64_t at;
            auto value = base.arg(2).simplify();
            if (!base.arg(1).is_numeral_u64(at) || at >= n || !value.is_numeral())
                return nullptr;
            if (!image->data[at])
                image->data[at] = value; // The outermost store is the latest one.
            base = base.arg(0);
        }
        return image;
    }
    bool describes(const z3::expr &bytes) const { return z3::eq(stored, bytes); }
    uint64_t size() const { return data.size(); }
    // Exact unless the access wraps around the offset range, which the validity check before each access excludes.
    z3::expr read(const z3::expr &pos, unsigned count) const {
        auto &ctx = pos.ctx();
        uint64_t at;
        if (pos.is_numeral_u64(at))
            return at < data.size() ? leaf(at, count, ctx) : select(pos, count);
        unsigned bits = 0;
        while ((uint64_t{1} << bits) < data.size())
            ++bits;
        std::vector<z3::expr> index;
        for (unsigned i = 0; i < bits; ++i)
            index.push_back(pos.extract(i, i).simplify());
        auto tree = [&](auto &self, unsigned level, uint64_t prefix) -> z3::expr {
            if (prefix >= data.size())
                return select(pos, count);
            if (!level)
                return leaf(prefix, count, ctx);
            auto &bit = index[level - 1];
            uint64_t known, upper = prefix | uint64_t{1} << (level - 1);
            if (bit.is_numeral_u64(known))
                return self(self, level - 1, known ? upper : prefix);
            auto high = self(self, level - 1, upper), low = self(self, level - 1, prefix);
            return z3::eq(high, low) ? low : z3::ite(bit == 1, high, low);
        };
        auto inside = tree(tree, bits, 0);
        auto rest = pos.extract(31, bits).simplify();
        uint64_t above;
        if (rest.is_numeral_u64(above))
            return above ? select(pos, count) : inside;
        return z3::ite(rest == 0, inside, select(pos, count));
    }
};

enum class Storage { Global, Stack, Heap };
struct Object {
    z3::expr size, live, bytes, tags;
    Storage storage;
    unsigned alignment;
    bool readonly;
    // The canonical contents are always the byte and tag arrays; these two only answer loads faster.
    RecentWrites recent = {};
    std::shared_ptr<const ConstantImage> image = nullptr;
    std::optional<z3::expr> intBase = std::nullopt;
    std::vector<std::pair<uint32_t, uint32_t>> castSubBounds = {};
    bool castWholeObject = false;
    uint64_t writeVersion = 0;
    bool volatileLocal = false;
    bool setjmpClobbered = false;
};

// Pointers pack four 32-bit fields (MSB to LSB): subobject end, subobject start, monotonic region ID, and byte offset.
// Separately from the 8 stored bytes, provenance and byte order are tracked in tag arrays.
// Validate region liveness, width, write permission, and alignment before every memory access.
class Memory {
    std::vector<Object> objects;
    bool hasIntBases = false;
    bool hasClobbered = false;
    static z3::expr id(const z3::expr &p) { return p.extract(63, 32).simplify(); }
    static z3::expr offset(const z3::expr &p) { return p.extract(31, 0).simplify(); }

    // Only immutable decoded addresses are shared across branches; pin terms to prevent AST ID reuse.
    struct Decoded {
        z3::expr term;
        uint64_t upper, lower;
    };
    using Addresses = std::array<std::optional<Decoded>, 64>;
    std::shared_ptr<Addresses> addresses;
    const Decoded &decode(const z3::expr &p) const {
        auto &slot = (*addresses)[p.id() % addresses->size()];
        if (!slot || !z3::eq(slot->term, p))
            slot = Decoded{p, concrete(p.extract(127, 64)), concrete(p.extract(63, 0))};
        return *slot;
    }
    bool canDecode(const z3::expr &p) const {
        return addresses && p.is_numeral() && width(p) == 128;
    }

    template <class F> void each(const z3::expr &p, F f) const {
        if (canDecode(p)) {
            auto number = decode(p).lower >> 32;
            if (number && number <= objects.size())
                f(number - 1, p.ctx().bool_val(true));
            return;
        }
        auto obj = id(p);
        uint64_t number;
        if (obj.is_numeral_u64(number)) {
            if (number && number <= objects.size())
                f(number - 1, p.ctx().bool_val(true));
            return;
        }
        // For allocation success/failure or two-pointer selects, avoid touching regions absent from both arms.
        uint64_t yes, no;
        if (obj.is_ite() && obj.arg(1).is_numeral_u64(yes) && obj.arg(2).is_numeral_u64(no)) {
            if (yes && yes <= objects.size())
                f(yes - 1, obj.arg(0));
            if (no && no <= objects.size())
                f(no - 1, !obj.arg(0));
            return;
        }
        for (unsigned i = 0; i < objects.size(); ++i)
            f(i, obj == p.ctx().bv_val(i + 1, 32));
    }

  public:
    const std::vector<Object> &regions() const { return objects; }
    bool hasIntBase() const { return hasIntBases; }
    bool hasSetjmpClobbered() const { return hasClobbered; }
    void markSetjmpClobbered(const z3::expr &base) {
        object(base).setjmpClobbered = true;
        hasClobbered = true;
    }
    z3::expr isSetjmpClobbered(const z3::expr &p) const {
        auto &c = p.ctx();
        if (!hasClobbered)
            return c.bool_val(false);
        auto bad = c.bool_val(false);
        each(p, [&](unsigned i, const z3::expr &match) {
            if (objects[i].setjmpClobbered)
                bad = bad || match;
        });
        return bad.simplify();
    }
    z3::expr ptrIntAxioms(z3::context &c) const {
        z3::expr ax = c.bool_val(true);
        std::vector<unsigned> idxs;
        for (unsigned i = 0; i < objects.size(); ++i) {
            const auto &o = objects[i];
            if (!o.intBase)
                continue;
            idxs.push_back(i);
            const auto &base = *o.intBase;
            ax = ax && (base != 0);
            if (o.alignment > 1)
                ax = ax && ((base & c.bv_val(uint64_t(o.alignment - 1), 64)) == 0);
            ax = ax && z3::uge((base + o.size).simplify(), base);
        }
        for (size_t a = 0; a < idxs.size(); ++a) {
            const auto &oi = objects[idxs[a]];
            const auto &bi = *oi.intBase;
            auto ei = (bi + oi.size).simplify();
            for (size_t b = a + 1; b < idxs.size(); ++b) {
                const auto &oj = objects[idxs[b]];
                const auto &bj = *oj.intBase;
                auto ej = (bj + oj.size).simplify();
                ax = ax && (bi != bj) && (z3::ule(ei, bj) || z3::ule(ej, bi));
            }
        }
        return ax.simplify();
    }
    void merge(const z3::expr &condition, const Memory &yes) {
        need(objects.size() == yes.objects.size(), "incompatible object counts");
        for (size_t i = 0; i < objects.size(); ++i) {
            auto &no = objects[i];
            const auto &other = yes.objects[i];
            need(z3::eq(no.live, other.live) && z3::eq(no.size, other.size), "incompatible lifetimes");
            if (!z3::eq(no.bytes, other.bytes) || !z3::eq(no.tags, other.tags))
                no.recent.merge(condition, other.recent);
            if (!z3::eq(no.bytes, other.bytes))
                no.bytes = z3::ite(condition, other.bytes, no.bytes);
            if (!z3::eq(no.tags, other.tags))
                no.tags = z3::ite(condition, other.tags, no.tags);
            if (no.writeVersion != other.writeVersion || !z3::eq(no.bytes, other.bytes) || !z3::eq(no.tags, other.tags))
                no.writeVersion = std::max(no.writeVersion, other.writeVersion) + 1;
            no.volatileLocal = no.volatileLocal || other.volatileLocal;
            no.setjmpClobbered = no.setjmpClobbered || other.setjmpClobbered;
            if (!no.intBase && other.intBase)
                no.intBase = other.intBase;
            no.castWholeObject = no.castWholeObject || other.castWholeObject;
            for (const auto &sb : other.castSubBounds)
                if (std::find(no.castSubBounds.begin(), no.castSubBounds.end(), sb) == no.castSubBounds.end())
                    no.castSubBounds.push_back(sb);
        }
        hasIntBases = hasIntBases || yes.hasIntBases;
        hasClobbered = hasClobbered || yes.hasClobbered;
    }
    z3::expr allocate(const z3::expr &size, Storage kind, unsigned alignment, bool zero = false) {
        auto &ctx = size.ctx();
        need(objects.size() < envLimit("TMC_MAX_OBJECTS", 65536), "object budget");
        auto address = ctx.bv_sort(32);
        auto data = zero ? z3::const_array(address, ctx.bv_val(0, 8))
                         : ctx.constant(("@bytes." + std::to_string(objects.size())).c_str(),
                                        ctx.array_sort(address, ctx.bv_sort(8)));
        auto end = resize(size, 32);
        auto tags = z3::const_array(address, ctx.bv_val(0, 132));
        if (!addresses)
            addresses = std::make_shared<Addresses>();
        auto extent = resize(size, 64);
        if (addresses && size.is_numeral() && width(size) != 64)
            extent = extent.simplify();
        objects.push_back({extent, ctx.bool_val(true), data, tags, kind, alignment, false});
        return z3::concat(end, ctx.bv_val(uint64_t(objects.size()) << 32, 96)).simplify();
    }
    Object &object(const z3::expr &base) {
        auto n = concrete(base.extract(63, 0));
        need(!(n & UINT32_MAX) && n >> 32 && (n >> 32) <= objects.size(), "expected allocation base");
        return objects.at((n >> 32) - 1);
    }
    // Call once the initializer is stored; the object never changes afterwards.
    void sealConstant(const z3::expr &base) {
        auto &o = object(base);
        o.readonly = true;
        o.image = ConstantImage::make(o.bytes, o.size);
    }
    z3::expr valid(const z3::expr &p, unsigned bytes, unsigned align, bool write) const {
        if (canDecode(p)) {
            const auto &addr = decode(p);
            auto number = addr.lower >> 32;
            if (!number || number > objects.size())
                return p.ctx().bool_val(false);
            const auto &o = objects[number - 1];
            uint64_t size;
            if ((o.live.is_true() || o.live.is_false()) && o.size.is_numeral_u64(size))
                return p.ctx().bool_val(TmcCore_access(
                    uint32_t(addr.lower), uint32_t(addr.upper), uint32_t(addr.upper >> 32),
                    bytes, size, align, o.alignment, o.live.is_true(), write, o.readonly));
        }
        return valid(p, p.ctx().bv_val(bytes, 64), align, write);
    }
    z3::expr valid(const z3::expr &p, const z3::expr &bytes, unsigned align, bool write) const {
        auto &c = p.ctx();
        auto ok = c.bool_val(false);
        auto off = resize(offset(p), 64);
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            if (write && o.readonly)
                return;
            auto end = off + bytes;
            auto allowed = match && o.live && z3::ule(bytes, c.bv_val(UINT32_MAX, 64)) &&
                           z3::ule(end, o.size) &&
                           z3::uge(off, resize(p.extract(95, 64), 64)) &&
                           z3::ule(end, resize(p.extract(127, 96), 64));
            if (align > 1)
                allowed = allowed && (off & c.bv_val(align - 1, 64)) == 0;
            if (align > o.alignment)
                allowed = c.bool_val(false);
            ok = ok || allowed;
        });
        return ok.simplify();
    }
    template <class F> void eachRegion(const z3::expr &p, F f) const { each(p, f); }
    z3::expr aligned(const z3::expr &p, const z3::expr &al, const z3::expr &off) const {
        auto &c = p.ctx();
        auto pow2 = al != 0 && (al & (al - c.bv_val(1, 64))) == 0;
        auto mask = al - c.bv_val(1, 64);
        auto rel = resize(offset(p), 64) - off;
        auto ok = p == 0 && (off == 0 || (pow2 && (rel & mask) == 0));
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            ok = ok || (match && pow2 && z3::ule(al, c.bv_val(o.alignment, 64)) &&
                        (rel & mask) == 0);
        });
        return ok.simplify();
    }
    template <class Limit> z3::expr ptrToInt(const z3::expr &p, Limit limitFn) {
        auto &c = p.ctx();
        auto res = c.bv_val(0, 64);
        auto off = resize(offset(p), 64);
        auto matched = p == 0;
        uint64_t loVal = 0, hiVal = 0;
        bool hasSub = p.extract(95, 64).simplify().is_numeral_u64(loVal) &&
                      p.extract(127, 96).simplify().is_numeral_u64(hiVal);
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &o = objects[i];
            if (!o.intBase) {
                o.intBase = c.constant(("@addr." + std::to_string(i)).c_str(), c.bv_sort(64));
                hasIntBases = true;
            }
            uint64_t objSz = 0;
            bool concreteSize = o.size.simplify().is_numeral_u64(objSz);
            if (!hasSub) {
                if (z3::eq(p.extract(95, 64).simplify(), c.bv_val(0, 32)) &&
                    z3::eq(p.extract(127, 96).simplify(), resize(o.size, 32).simplify())) {
                    o.castWholeObject = true;
                } else {
                    auto wholeObj = (p.extract(95, 64) == c.bv_val(0, 32)) &&
                                    (p.extract(127, 96) == resize(o.size, 32));
                    limitFn((!match || wholeObj).simplify(), "symbolic subobject address cast");
                    o.castWholeObject = true;
                }
            } else if (!concreteSize) {
                limitFn(!match, "symbolic subobject address cast");
            } else if (loVal > 0 || hiVal < objSz) {
                auto sb = std::make_pair(uint32_t(loVal), uint32_t(hiVal));
                if (std::find(o.castSubBounds.begin(), o.castSubBounds.end(), sb) == o.castSubBounds.end())
                    o.castSubBounds.push_back(sb);
            } else {
                o.castWholeObject = true;
            }
            if (o.castSubBounds.size() > 1 || (o.castWholeObject && !o.castSubBounds.empty()))
                limitFn(!match, "ambiguous subobject address cast");
            matched = matched || match;
            res = z3::ite(match, (*o.intBase + off).simplify(), res);
        });
        limitFn(matched.simplify(), "unsupported non-data pointer cast");
        return res.simplify();
    }
    template <class Limit> z3::expr intToPtr(const z3::expr &v, Limit limitFn) {
        auto &c = v.ctx();
        auto val = resize(v, 64);
        auto nullPtr = c.bv_val(0, 128);
        // Preserve full 64-bit identity in unresolved non-null pointers (hi=val[63:32], id=UINT32_MAX, off=val[31:0]).
        auto invalid = z3::concat(val.extract(63, 32),
                       z3::concat(c.bv_val(0, 32),
                       z3::concat(c.bv_val(UINT32_MAX, 32), val.extract(31, 0))));
        auto bodyRes = z3::ite(val == 0, nullPtr, invalid);
        auto endRes = bodyRes;
        auto matchedBody = c.bool_val(false);
        auto matchedEnd = c.bool_val(false);
        auto ambiguousEnd = c.bool_val(false);
        for (unsigned i = 0; i < objects.size(); ++i) {
            auto &o = objects[i];
            if (!o.intBase)
                continue;
            need(o.castSubBounds.size() <= 1 && !(o.castWholeObject && !o.castSubBounds.empty()),
                 "ambiguous subobject address cast");
            auto rel = (val - *o.intBase).simplify();
            auto inBody = o.live && z3::ult(rel, o.size);
            auto atEnd = z3::ule(rel, o.size) && !inBody;
            auto lo32 = c.bv_val(0, 32);
            auto hi32 = o.castWholeObject ? resize(o.size, 32) : c.bv_val(0, 32);
            auto rel32 = resize(rel, 32);
            for (const auto &[slo, shi] : o.castSubBounds) {
                auto inSub = z3::uge(rel32, c.bv_val(slo, 32)) && z3::ule(rel32, c.bv_val(shi, 32));
                lo32 = z3::ite(inSub, c.bv_val(slo, 32), lo32);
                hi32 = z3::ite(inSub, c.bv_val(shi, 32), hi32);
            }
            auto ptr = z3::concat(hi32, z3::concat(lo32,
                       z3::concat(c.bv_val(i + 1, 32), rel32)));
            bodyRes = z3::ite(val != 0 && inBody, ptr, bodyRes);
            matchedBody = matchedBody || inBody;
            ambiguousEnd = ambiguousEnd || (matchedEnd && atEnd);
            matchedEnd = matchedEnd || atEnd;
            endRes = z3::ite(val != 0 && atEnd, ptr, endRes);
        }
        // Live interior matches are uniquely disjoint; only ambiguous non-interior (one-past/dead) matches fail closed.
        limitFn(val == 0 || matchedBody || !ambiguousEnd, "ambiguous integer-to-pointer address");
        return z3::ite(val == 0, nullPtr, z3::ite(matchedBody, bodyRes, endRes)).simplify();
    }
    // CBMC's __CPROVER_r_ok/__CPROVER_w_ok check against the full allocated object rather than subobject bounds.
    z3::expr objectValid(const z3::expr &p, const z3::expr &bytes, bool write) const {
        auto &c = p.ctx();
        auto ok = c.bool_val(false);
        auto off = resize(offset(p), 64);
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            if (write && o.readonly)
                return;
            auto end = off + bytes;
            auto allowed = match && o.live && z3::ule(bytes, c.bv_val(UINT32_MAX, 64)) &&
                           z3::ule(end, o.size);
            ok = ok || allowed;
        });
        return ok.simplify();
    }
    // Free/size queries apply to the whole allocation from pointer provenance, not a subobject.
    z3::expr objectSize(const z3::expr &p) const {
        auto size = p.ctx().bv_val(0, 64);
        each(p, [&](unsigned i, const z3::expr &match) {
            size = z3::ite(match, objects[i].size, size);
        });
        return size.simplify();
    }
    z3::expr objectLive(const z3::expr &p) const {
        auto ok = p.ctx().bool_val(false);
        each(p, [&](unsigned i, const z3::expr &match) {
            ok = ok || (match && objects[i].live);
        });
        return ok.simplify();
    }
    z3::expr heapSize(const z3::expr &p) const {
        auto size = p.ctx().bv_val(0, 64);
        each(p, [&](unsigned i, const z3::expr &match) {
            if (objects[i].storage == Storage::Heap)
                size = z3::ite(match, objects[i].size, size);
        });
        return size.simplify();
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
    // Allocate a new region ID and make the preserved prefix visible only on success.
    // Array terms are immutable, so writes to the old region on failure remain independent.
    z3::expr reallocate(const z3::expr &p, const z3::expr &size, const z3::expr &success,
                        const z3::expr &releaseOnFailure) {
        auto &c = p.ctx();
        auto next = allocate(size, Storage::Heap, 16);
        auto &dest = objects.back();
        dest.live = success;
        auto retire = (success || releaseOnFailure).simplify();
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &old = objects[i];
            if (&old == &dest || old.storage != Storage::Heap || old.live.is_false())
                return;
            auto selected = match.simplify();
            if (selected.is_false())
                return;
            old.live = (old.live && !(selected && retire)).simplify();
            auto previous = old.size.simplify();
            uint64_t from, to;
            bool known = previous.is_numeral_u64(from) && size.is_numeral_u64(to);
            bool share = known && TmcCore_prefix(from,to);
            if (known && selected.is_true())
                dest.recent = old.recent.prefix(from, to);
            auto preserve = [&](const z3::expr &prior, const z3::expr &fresh) {
                if (share)
                    return selected.is_true() ? prior : z3::ite(selected,prior,fresh);
                auto index = z3::expr(c,Z3_mk_fresh_const(c,"prefix",c.bv_sort(32)));
                auto inside = selected && z3::ult(resize(index,64),previous);
                return z3::lambda(index,z3::ite(inside,z3::select(prior,index),z3::select(fresh,index)));
            };
            dest.bytes = preserve(old.bytes,dest.bytes);
            dest.tags = preserve(old.tags,dest.tags);
        });
        return z3::ite(success,next,c.bv_val(0,128));
    }
    // Narrow bounds only after the caller verifies the member start is within the parent.
    static z3::expr tail(const z3::expr &p, unsigned stride) {
        need(stride > 0, "zero size array element");
        auto start = offset(p);
        auto end = p.extract(127,96);
        auto available = (end-start).simplify();
        uint64_t n;
        if (available.is_numeral_u64(n))
            end = start + p.ctx().bv_val(TmcCore_tail(uint32_t(n),stride),32);
        else if (stride != 1)
            end = end - z3::urem(available,p.ctx().bv_val(stride,32));
        return z3::concat(end,z3::concat(start,p.extract(63,0))).simplify();
    }
    // Prevent large indices from wrapping into valid offsets upon low-bit truncation.
    template <class Check>
    z3::expr advance(const z3::expr &p, const z3::expr &delta, Check check) const {
        auto sum = resize(offset(p), 128) + delta;
        auto &c = p.ctx();
        check(z3::ule(sum, c.bv_val(UINT32_MAX, 128)), "pointer offset overflow");
        auto q = z3::concat(p.extract(127, 32), resize(sum, 32)).simplify();
        check(valid(q, 0, 1, false), "pointer outside object");
        return q;
    }
    z3::expr tag(const z3::expr &p) const {
        auto result = p.ctx().bv_val(0, 132);
        each(p, [&](unsigned i, const z3::expr &match) {
            result = z3::ite(match, z3::select(objects[i].tags, offset(p)), result);
        });
        return result.simplify();
    }
    // Whether reading `count` bytes selects among many elements of a constant table, so that the result is large.
    bool selectsTable(const z3::expr &p, unsigned count) const {
        constexpr unsigned small = 16;
        if (p.is_numeral() || offset(p).is_numeral())
            return false;
        bool table = false;
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &o = objects[i];
            table = table || (!match.is_false() && o.image && o.image->size() / count > small && o.image->describes(o.bytes));
        });
        return table;
    }
    z3::expr read(const z3::expr &p, unsigned count) const {
        need(count > 0 && count <= 16, "load width");
        auto &ctx = p.ctx();
        auto pos = offset(p);
        auto result = ctx.bv_val(0, count * 8);
        each(p, [&](unsigned i, const z3::expr &match) {
            const auto &data = objects[i].bytes;
            const auto &image = objects[i].image;
            auto select = [&] {
                auto value = z3::select(data, pos);
                for (unsigned j = 1; j < count; ++j)
                    value = z3::concat(z3::select(data, pos + ctx.bv_val(j, 32)), value);
                return value;
            };
            auto value = image && image->describes(data) ? image->read(pos, count) : select();
            result = z3::ite(match, value, result);
        });
        return result.simplify();
    }
    template <class Limit>
    z3::expr load(const z3::expr &p, unsigned n, bool pointer, Limit limit, unsigned *hits=nullptr) const {
        uint64_t number;
        if (canDecode(p))
            number = decode(p).lower >> 32;
        else if (!id(p).is_numeral_u64(number))
            number = 0;
        if (number && number<=objects.size()) {
            if (auto *write = objects[number-1].recent.find(offset(p), n, pointer)) {
                if (hits)
                    ++*hits;
                return write->value;
            }
        }
        auto raw = read(p, n);
        auto &ctx = p.ctx();
        auto first = tag(p).extract(131, 4);
        auto plain = ctx.bool_val(true), complete = ctx.bool_val(true);
        for (unsigned j = 0; j < n; ++j) {
            auto part = tag((p + ctx.bv_val(j, 128)).simplify());
            plain = plain && part == 0;
            if (pointer)
                complete = complete && part == z3::concat(first, ctx.bv_val(j + 1, 4));
        }
        if (!pointer) {
            limit(plain, "pointer representation read as integer");
            return raw;
        }
        limit(complete || (plain && raw == 0), "non-pointer bytes used as pointer");
        return first.simplify();
    }
    // Preserve full pointer provenance when ABI lowers pointer-bearing structs into i64 arrays.
    template <class Limit>
    std::pair<z3::expr, std::optional<z3::expr>> loadRawOrPointer(const z3::expr &p, Limit limit) const {
        auto raw = read(p, 8);
        auto &ctx = p.ctx();
        auto first = tag(p).extract(131, 4);
        auto plain = ctx.bool_val(true), complete = ctx.bool_val(true);
        for (unsigned j = 0; j < 8; ++j) {
            auto part = tag((p + ctx.bv_val(j, 128)).simplify());
            plain = plain && part == 0;
            complete = complete && part == z3::concat(first, ctx.bv_val(j + 1, 4));
        }
        plain = plain.simplify();
        complete = complete.simplify();
        if (plain.is_true())
            return {raw, std::nullopt};
        if (complete.is_true())
            return {ctx.bv_val(0, 64), first.simplify()};
        limit(complete || (plain && raw == 0), "pointer representation read as integer");
        return {ctx.bv_val(0, 64), z3::ite(complete, first, ctx.bv_val(0, 128)).simplify()};
    }
    // Build a single-byte expression from the pre-transfer array so overlapping memmove reads prior provenance.
    void transfer(const z3::expr &dest, const z3::expr &src, const z3::expr &count, bool fill) {
        auto &ctx = dest.ctx();
        auto index = z3::expr(ctx, Z3_mk_fresh_const(ctx, "index", ctx.bv_sort(32)));
        auto delta = index - offset(dest);
        auto inside = z3::uge(index, offset(dest)) && z3::ult(resize(delta, 64), count);
        auto value = resize(src, 8);
        auto mark = ctx.bv_val(0, 132);
        if (!fill) {
            auto source = z3::concat(src.extract(127, 32), offset(src) + delta);
            value = read(source, 1);
            mark = tag(source);
        }
        each(dest, [&](unsigned i, const z3::expr &match) {
            auto &o = objects[i];
            auto update = [&](const z3::expr &prior, const z3::expr &next) {
                return z3::lambda(index, z3::ite(match && inside, next, z3::select(prior, index)));
            };
            uint64_t length;
            if (match.is_true() && count.simplify().is_numeral_u64(length))
                o.recent.invalidate(offset(dest), length);
            else
                o.recent.clear();
            o.bytes = update(o.bytes, value);
            o.tags = update(o.tags, mark);
            ++o.writeVersion;
            uint64_t offVal = 0, cntVal = 0, objSz = 0;
            if (match.is_true() && offset(dest).is_numeral_u64(offVal) && offVal == 0 &&
                count.simplify().is_numeral_u64(cntVal) && o.size.simplify().is_numeral_u64(objSz) &&
                cntVal >= objSz)
                o.setjmpClobbered = false;
        });
    }
    void havocObject(const z3::expr &p, unsigned serial) {
        auto &ctx = p.ctx();
        auto addrSort = ctx.bv_sort(32);
        auto zeroTags = z3::const_array(addrSort, ctx.bv_val(0, 132));
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &o = objects[i];
            o.recent.clear();
            auto freshBytes = ctx.constant(
                ("@havoc." + std::to_string(serial) + "." + std::to_string(i)).c_str(),
                ctx.array_sort(addrSort, ctx.bv_sort(8)));
            o.bytes = match.is_true() ? freshBytes : z3::ite(match, freshBytes, o.bytes);
            o.tags = match.is_true() ? zeroTags : z3::ite(match, zeroTags, o.tags);
            ++o.writeVersion;
            if (match.is_true())
                o.setjmpClobbered = false;
        });
    }
    void havocSlice(const z3::expr &p, const z3::expr &count, unsigned serial) {
        auto &ctx = p.ctx();
        auto addrSort = ctx.bv_sort(32);
        auto index = z3::expr(ctx, Z3_mk_fresh_const(ctx, "hidx", addrSort));
        auto delta = index - offset(p);
        auto inside = z3::uge(index, offset(p)) && z3::ult(resize(delta, 64), count);
        auto zeroTag = ctx.bv_val(0, 132);
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &o = objects[i];
            o.recent.clear();
            auto freshBytes = ctx.constant(
                ("@havoc." + std::to_string(serial) + "." + std::to_string(i)).c_str(),
                ctx.array_sort(addrSort, ctx.bv_sort(8)));
            o.bytes = z3::lambda(index, z3::ite(match && inside, z3::select(freshBytes, index),
                                                z3::select(o.bytes, index)));
            o.tags = z3::lambda(index, z3::ite(match && inside, zeroTag, z3::select(o.tags, index)));
            ++o.writeVersion;
        });
    }
    void write(const z3::expr &p, const z3::expr &value, bool pointer = false) {
        auto pos = offset(p);
        auto n = pointer ? 8 : (width(value) + 7) / 8;
        auto bits = resize(value, n * 8);
        each(p, [&](unsigned i, const z3::expr &match) {
            auto &o = objects[i];
            if (match.is_true())
                o.recent.add({pos, pointer ? value : bits, n, pointer});
            else
                o.recent.clear();
            auto &data = o.bytes;
            auto updated = data;
            auto &tags = o.tags;
            auto marked = tags;
            for (unsigned j = 0; j < n; ++j) {
                auto index = (pos + p.ctx().bv_val(j, 32)).simplify();
                updated = z3::store(updated, index, bits.extract(j * 8 + 7, j * 8).simplify());
                auto mark = pointer  ? z3::concat(value, p.ctx().bv_val(j + 1, 4))
                                     : p.ctx().bv_val(0, 132);
                if (!marked.is_app() || marked.decl().decl_kind() != Z3_OP_CONST_ARRAY ||
                    !z3::eq(marked.arg(0), mark))
                    marked = z3::store(marked, index, mark);
            }
            data = match.is_true() ? updated : z3::ite(match, updated, data);
            tags = match.is_true() ? marked : z3::ite(match, marked, tags);
            ++o.writeVersion;
            uint64_t offVal = 0, objSz = 0;
            if (match.is_true() && pos.is_numeral_u64(offVal) && offVal == 0 &&
                o.size.simplify().is_numeral_u64(objSz) && n >= objSz)
                o.setjmpClobbered = false;
        });
    }
};
} // namespace ir
