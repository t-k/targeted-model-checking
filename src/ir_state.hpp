#pragma once
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace ir {
// Match only branch points at the same trace depth so ancestor cycles are not pruned as explored.
// Compare full keys rather than hashes, and pin Z3 expressions to prevent AST ID reuse.
// Once the table is full, states stop being added but keep being compared: a live term whose ID is not pinned cannot
// share an ID with a pinned one, so a match is still exact.
// Consecutive states differ in a few places only. A key therefore lists the numbers of its sections (a memory region, a
// stack frame, the accesses to one object, ...), and equal sections share one number and are stored once.
class Seen {
  public:
    static constexpr const char *variable = "TMC_MAX_STATE_WORDS";
    static constexpr size_t defaultWords = 64000000; // 8 bytes each, so about 512 MB of keys.

  private:
    struct KeyHash {
        size_t operator()(const std::vector<uint64_t> &k) const noexcept {
            uint64_t h = 14695981039346656037ULL ^ k.size();
            for (uint64_t x : k) {
                h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return static_cast<size_t>(h);
        }
    };
    // What one table entry and one pinned term occupy beside the words of a key: nodes, headers, and the term itself.
    static constexpr size_t entryWords = 10, termWords = 16;
    std::unordered_set<std::vector<uint64_t>, KeyHash> keys;
    std::unordered_map<std::vector<uint64_t>, uint64_t, KeyHash> sections;
    std::unordered_map<unsigned,z3::expr> pinned;
    size_t words = 0, capacity;
    bool refused = false;

  public:
    explicit Seen(size_t maxWords = defaultWords) : capacity(maxWords) {}
    size_t states() const { return keys.size(); }
    // Whether a new state had to be left out, so equal states may be explored more than once.
    bool overflowed() const { return refused; }
    template<class State> bool duplicate(const State &s) {
        const bool growing = words < capacity;
        if (!s.jumpBufs.empty() || !s.assignsScopes.empty() || !s.varargTypes.empty() || !s.freshRegions.empty())
            return false;
        auto &t = s.threads;
        std::vector<uint64_t> key, part;
        auto *out = &key;
        bool known = true; // Whether every section has been seen before.
        auto put = [&](uint64_t x) { out->push_back(x); };
        // Every section starts at a position that the numbers before it determine and describes its own length, so equal
        // numbers at equal positions mean equal contents.
        auto section = [&](auto describe) {
            part.clear();
            out = &part;
            describe();
            out = &key;
            auto found = sections.find(part);
            if (found == sections.end() && growing) {
                words += part.size() + entryWords;
                found = sections.emplace(part, sections.size()).first;
            }
            known = known && found != sections.end();
            put(found == sections.end() ? UINT64_MAX : found->second);
        };
        auto ptr = [&](const auto *p) { put(reinterpret_cast<uintptr_t>(p)); };
        auto term = [&](const z3::expr &x) {
            if (growing && pinned.try_emplace(x.id(),x).second)
                words += termWords;
            put(x.id());
        };
        put(t.trace.size());
        term(s.guard);
        put(s.fixed.size());
        for (auto &kv : s.fixed) {
            term(kv.first);
            term(kv.second);
        }
        put(s.mem.regions().size());
        for (auto &o : s.mem.regions()) section([&] {
            term(o.size);
            term(o.live);
            term(o.bytes);
            term(o.tags);
            put(static_cast<unsigned>(o.storage));
            put(o.alignment);
            put(o.readonly);
            put(o.intBase.has_value());
            if (o.intBase)
                term(*o.intBase);
            put(o.castWholeObject);
            put(o.castSubBounds.size());
            for (auto &[lo, hi] : o.castSubBounds) {
                put(lo);
                put(hi);
            }
        });
        auto clock = [&](const Clock &c) {
            for (unsigned i=0;i<t.workers.size();++i)
                put(c.stamps[i]);
        };
        put(t.workers.size());
        put(t.atomicOwner.value_or(UINT32_MAX));
        clock(t.closed);
        put(t.races.history.size());
        // The history is sorted by address, and the upper half of an address names the object.
        for (auto at = t.races.history.begin(); at != t.races.history.end();) section([&] {
            const auto object = std::get<0>(at->first) >> 32;
            for (; at != t.races.history.end() && std::get<0>(at->first) >> 32 == object; ++at) {
                auto [lo,hi,worker,writing,atomic] = at->first;
                put(lo); put(hi); put(worker); put(writing); put(atomic); put(at->second);
            }
        });
        section([&] {
            put(t.ranges.size());
            for (const auto &r : t.ranges) {
                term(r.start); term(r.end);
                put(r.worker); put(r.stamp); put(r.write); put(r.atomic);
            }
            put(t.releases.size());
            for (const auto &r : t.releases) {
                term(r.start); term(r.end); term(r.live);
                clock(r.clock);
            }
            put(t.races.released.size());
            for (auto &[region,released] : t.races.released) {
                put(region.first); put(region.second);
                clock(released);
            }
            put(t.destroyedConditions.size());
            for (auto &[address,destroyed] : t.destroyedConditions) {
                put(address);
                put(destroyed);
            }
            put(t.locks.size());
            for (auto &[address,lock] : t.locks) {
                put(address);
                put(lock.owner.value_or(UINT32_MAX));
                put(lock.destroyed);
                clock(lock.released);
            }
            put(t.rwlocks.size());
            for (auto &[address,rw] : t.rwlocks) {
                put(address);
                put(rw.writer.value_or(UINT32_MAX));
                put(rw.destroyed);
                put(rw.readers.size());
                for (auto &[wid,cnt] : rw.readers) {
                    put(wid);
                    put(cnt);
                }
                clock(rw.writeReleased);
                clock(rw.readReleased);
            }
            put(t.onces.size());
            for (auto &[address,once] : t.onces) {
                put(address);
                put(once.state);
                put(once.owner.value_or(UINT32_MAX));
                clock(once.doneClock);
            }
            put(t.moHistory.size());
            for (auto &[loc, entries] : t.moHistory) {
                put(loc.first);
                put(loc.second);
                put(entries.size());
                for (auto &e : entries) {
                    term(e.value);
                    put(e.pointer);
                    put(e.width);
                    put(e.writer);
                    put(e.stamp);
                    put(e.hasRelease);
                    if (e.hasRelease)
                        clock(e.releaseClock);
                }
            }
            put(t.moTainted.size());
            for (auto &[a, sz] : t.moTainted) {
                put(a);
                put(sz);
            }
            put(t.moSymbolicAtomics.size());
            for (auto &[sp, sn] : t.moSymbolicAtomics) {
                term(sp);
                term(sn);
            }
        });
        put(t.workers.size());
        for (unsigned i=0;i<t.workers.size();++i) {
            auto &w = t.workers[i];
            section([&] {
            put(w.joining.value_or(UINT32_MAX));
            put(w.locking.value_or(UINT64_MAX));
            put(w.rwRdLocking.value_or(UINT64_MAX));
            put(w.rwWrLocking.value_or(UINT64_MAX));
            put(w.onceWaiting.value_or(UINT64_MAX));
            put(w.waiting.value_or(UINT64_MAX));
            put(w.relock.value_or(UINT64_MAX));
            put(w.tls.size());
            for (auto &p : w.tls)
                term(p);
            put(w.timedCalls);
            put(w.spuriousWakeups);
            put(w.unsignaled);
            put(w.timedResult.has_value());
            if (w.timedResult)
                term(*w.timedResult);
            put(w.joined);
            clock(w.clock);
            put(w.releaseFence.has_value());
            if (w.releaseFence)
                clock(*w.releaseFence);
            put(w.pendingAcquire.has_value());
            if (w.pendingAcquire)
                clock(*w.pendingAcquire);
            put(w.result.has_value());
            if (w.result)
                term(*w.result);
            });
            // Every thread is re-selected at a scheduling point, so which thread ran last does not affect future behavior.
            auto &frames = i==t.active ? s.frames : w.paused;
            put(frames.size());
            for (auto &frame : frames) section([&] {
                ptr(frame.function);
                ptr(frame.pc);
                ptr(frame.caller);
                put(frame.values.size());
                for (auto &[v,x] : frame.values) {
                    ptr(v);
                    term(x);
                }
                put(frame.aggPtrs.size());
                for (auto &[v,slots] : frame.aggPtrs) {
                    ptr(v);
                    put(slots.size());
                    for (auto &[off,p] : slots) {
                        put(off);
                        term(p);
                    }
                }
                put(frame.iterations.size());
                for (auto &[block,n] : frame.iterations) {
                    ptr(block);
                    put(n);
                }
                put(frame.dynamicLocals.size());
                for (auto index : frame.dynamicLocals)
                    put(index);
                put(frame.locals.size());
                for (auto &p : frame.locals)
                    term(p);
                put(frame.varargs.has_value());
                if (frame.varargs)
                    term(*frame.varargs);
                put(frame.onceFinish.value_or(UINT64_MAX));
                put(frame.undefValues.size());
                for (auto *v : frame.undefValues)
                    ptr(v);
                put(frame.undefBits.size());
                for (auto &[v, bits] : frame.undefBits) {
                    ptr(v);
                    put(bits.size());
                    for (bool b : bits)
                        put(b);
                }
            });
        }
        if (!growing) {
            if (known && keys.count(key))
                return true;
            refused = true;
            return false;
        }
        auto size = key.size();
        if (!keys.insert(std::move(key)).second)
            return true;
        words += size + entryWords;
        return false;
    }
};
} // namespace ir
