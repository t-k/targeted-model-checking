#pragma once
#include "ir_intervals.hpp"
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <z3++.h>

namespace ir {
// Names for the results of large constant-table lookups. A result that selects the next element would otherwise repeat
// the whole selection in every later term. Each name equals a total function of the terms it was built from, so adding
// its definition never excludes an execution, and leaving it out only admits more of them. A query is therefore
// unsatisfiable if it already is without the definitions, and exact with all definitions that it depends on.
class Definitions {
  public:
    // What a term is computed from in the end.
    struct Footprint {
        std::vector<z3::expr> unknowns; // Scalar constants.
        bool exact = true; // Whether they alone determine the value; it may read an unknown array as well.
    };

  private:
    struct Entry {
        z3::expr name, value;
        std::vector<size_t> uses; // Names that occur in the value; always older ones.
        Footprint footprint;
    };
    std::vector<Entry> entries;
    std::unordered_map<unsigned, size_t> byName, byValue; // Keyed by the IDs of terms that `entries` keeps alive.
    std::unordered_map<uint64_t, Bounds> ranges;

    // Lambda bodies contain names as well: a copied array reads the stored results at a bound index.
    std::vector<size_t> occurrences(const z3::expr &term) const {
        std::vector<size_t> found;
        std::unordered_set<unsigned> seen;
        std::vector<z3::expr> work{term};
        while (!work.empty()) {
            auto x = work.back();
            work.pop_back();
            if (!seen.insert(x.id()).second)
                continue;
            if (x.is_quantifier()) {
                work.push_back(x.body());
                continue;
            }
            if (!x.is_app())
                continue;
            if (auto it = byName.find(x.id()); it != byName.end())
                found.push_back(it->second);
            for (unsigned i = 0; i < x.num_args(); ++i)
                work.push_back(x.arg(i));
        }
        return found;
    }

  public:
    bool empty() const { return entries.empty(); }
    size_t size() const { return entries.size(); }
    // Bounds of the names, in the key format of Intervals.
    const std::unordered_map<uint64_t, Bounds> *known() const { return &ranges; }

    // Equal values share one name, so that equal states stay equal.
    z3::expr name(const z3::expr &value) {
        if (auto it = byValue.find(value.id()); it != byValue.end())
            return entries[it->second].name;
        auto &ctx = value.ctx();
        auto name = ctx.bv_const(("@table." + std::to_string(entries.size())).c_str(), value.get_sort().bv_size());
        auto uses = occurrences(value);
        auto from = collect(value);
        for (bool sign : {false, true}) {
            Intervals intervals;
            intervals.names = &ranges;
            intervals.budget = 65536;
            if (auto bounds = intervals.bounds(value, sign))
                ranges.emplace(uint64_t(name.id()) << 1 | sign, *bounds);
        }
        byName.emplace(name.id(), entries.size());
        byValue.emplace(value.id(), entries.size());
        entries.push_back({name, value, std::move(uses), std::move(from)});
        return name;
    }

    // Of the term with every name replaced by its value.
    const Footprint &footprint(const z3::expr &term) {
        if (auto it = footprints.find(term.id()); it != footprints.end())
            return it->second.second;
        if (footprints.size() >= 4096)
            footprints.clear();
        return footprints.emplace(term.id(), std::pair{term, collect(term)}).first->second.second;
    }

  private:
    // Path conditions come back with every query. The term is stored to keep its ID in use.
    std::unordered_map<unsigned, std::pair<z3::expr, Footprint>> footprints;
    Footprint collect(const z3::expr &term) const {
        Footprint found;
        std::vector<z3::expr> work{term};
        std::unordered_set<unsigned> seen;
        while (!work.empty()) {
            auto x = work.back();
            work.pop_back();
            if (!seen.insert(x.id()).second)
                continue;
            if (x.is_quantifier()) {
                work.push_back(x.body());
                continue;
            }
            if (!x.is_app())
                continue;
            if (auto it = byName.find(x.id()); it != byName.end()) {
                auto &from = entries[it->second].footprint;
                work.insert(work.end(), from.unknowns.begin(), from.unknowns.end());
                found.exact = found.exact && from.exact;
            } else if (x.decl().decl_kind() == Z3_OP_UNINTERPRETED) {
                if (x.num_args() || !(x.is_bv() || x.is_bool()))
                    found.exact = false;
                else
                    found.unknowns.push_back(x);
            }
            for (unsigned i = 0; i < x.num_args(); ++i)
                work.push_back(x.arg(i));
        }
        return found;
    }

  public:
    // Every name that the term depends on, directly or through other definitions; ascending.
    std::vector<size_t> closure(const z3::expr &term) const {
        if (entries.empty())
            return {};
        auto work = occurrences(term);
        std::vector<bool> needed(entries.size());
        for (size_t i = 0; i < work.size(); ++i) {
            if (needed[work[i]])
                continue;
            needed[work[i]] = true;
            auto &uses = entries[work[i]].uses;
            work.insert(work.end(), uses.begin(), uses.end());
        }
        std::vector<size_t> out;
        for (size_t i = 0; i < needed.size(); ++i)
            if (needed[i])
                out.push_back(i);
        return out;
    }
    // The goal together with what defines the names it depends on.
    z3::expr defined(const z3::expr &goal, const std::vector<size_t> &names) const {
        z3::expr_vector parts(goal.ctx());
        parts.push_back(goal);
        for (auto i : names)
            parts.push_back(entries[i].name == entries[i].value);
        return names.empty() ? goal : z3::mk_and(parts);
    }
    z3::expr defined(const z3::expr &goal) const { return defined(goal, closure(goal)); }
    // The goal with nothing but the smallest and largest element known about each lookup.
    z3::expr relaxed(const z3::expr &goal, const std::vector<size_t> &names) const {
        z3::expr_vector parts(goal.ctx());
        parts.push_back(goal);
        for (auto i : names) {
            auto &name = entries[i].name;
            unsigned bits = name.get_sort().bv_size();
            if (auto it = ranges.find(uint64_t(name.id()) << 1); it != ranges.end())
                parts.push_back(z3::uge(name, goal.ctx().bv_val(it->second.lo, bits)) &&
                                z3::ule(name, goal.ctx().bv_val(it->second.hi, bits)));
        }
        return z3::mk_and(parts);
    }
    // Those of the names (as returned by `closure`) that depend, in either direction, on more than `limit` names in total.
    // Lookups that merely occur in the same goal do not count: selecting directly multiplies the size of the term only
    // along a chain of lookups.
    std::vector<size_t> entangled(const std::vector<size_t> &names, size_t limit) const {
        std::unordered_map<size_t, size_t> parent, count;
        auto root = [&](size_t i) {
            while (parent.at(i) != i)
                i = parent[i] = parent.at(parent.at(i));
            return i;
        };
        for (auto i : names)
            parent.emplace(i, i);
        for (auto i : names)
            for (auto used : entries[i].uses)
                parent[root(i)] = root(used);
        for (auto i : names)
            ++count[root(i)];
        std::vector<size_t> out;
        for (auto i : names)
            if (count[root(i)] > limit)
                out.push_back(i);
        return out;
    }
    // The same term without any names, for evaluation in a model that may not mention them.
    z3::expr expand(const z3::expr &term) const { return expand(term, closure(term)); }
    // The same term without the given names, which must be ascending and include every user of each of them.
    z3::expr expand(z3::expr term, const std::vector<size_t> &names) const {
        for (auto it = names.rbegin(); it != names.rend(); ++it) {
            z3::expr_vector from(term.ctx()), to(term.ctx());
            from.push_back(entries[*it].name);
            to.push_back(entries[*it].value);
            term = term.substitute(from, to);
        }
        return term;
    }
};
} // namespace ir
