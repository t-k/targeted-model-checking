// Represent each nested loop level with its own variable and validate inferred index inverses before use.
template <class Prove> inline Executor::Arrays Executor::grid(Arrays initial, const Events &events, Prove prove) {
    auto substitute = [&](z3::expr e, const auto &axes, const auto &values) {
        z3::expr_vector source(ctx), target(ctx);
        for (size_t i = 0; i < axes.size(); ++i) {
            source.push_back(axes[i]);
            target.push_back(values[i]);
        }
        return simplify(e.substitute(source, target));
    };
    for (auto &write : events.accesses) {
        if (!write.value)
            continue;
        auto point = slot(write.name);
        auto &axes = write.axes;
        require(!axes.empty());
        std::vector<z3::expr> zero(axes.size(), bv(0)), ordinals, otherAxes;
        for (unsigned i = 0; i < axes.size(); ++i) {
            auto one = zero;
            one[i] = bv(1);
            for (unsigned bit = 0; bit < point.get_sort().bv_size(); bit += 32) {
                auto coord = simplify(write.index.extract(bit + 31, bit));
                auto start = substitute(coord, axes, zero);
                uint64_t step;
                if (!simplify(substitute(coord, axes, one) - start).is_numeral_u64(step) || !step)
                    continue;
                auto inv = inverse(uint32_t(step));
                auto distance = point.extract(bit + 31, bit) - start;
                auto candidate = simplify((z3::lshr(distance, bv(inv.shift)) * bv(inv.factor)) & bv(inv.mask));
                auto valid = [&](const z3::expr &guess) {
                    auto restore = replace(guess, point, write.index);
                    try {
                        prove(z3::implies(write.guard, restore == axes[i]));
                        return true;
                    } catch (const Unsupported &) {
                        return false;
                    }
                };
                if (!valid(candidate)) {
                    // For row-major or column-major linearized indices, mod out larger strides before dividing.
                    std::set<uint32_t> strides;
                    for (size_t j = 0; j < axes.size(); ++j) {
                        auto sample = zero;
                        sample[j] = bv(1);
                        uint64_t distance;
                        if (simplify(substitute(coord, axes, sample) - start).is_numeral_u64(distance))
                            strides.insert(distance);
                    }
                    auto upper = strides.upper_bound(step);
                    auto offset = point.extract(bit + 31, bit) - start;
                    if (upper != strides.end())
                        offset = z3::urem(offset, bv(*upper));
                    candidate = simplify(z3::udiv(offset, bv(step)));
                    if (!valid(candidate))
                        continue;
                }
                ordinals.push_back(candidate);
                break;
            }
            if (ordinals.size() == i) {
                // An axis executed at most once can be reconstructed as 0 even when absent from the index.
                prove(z3::implies(write.guard, axes[i] == bv(0)));
                ordinals.push_back(bv(0));
            }
            otherAxes.push_back(ctx.bv_const(("@other" + std::to_string(i)).c_str(), 32));
        }
        // Preserve statement order within the same iteration of a loop body; otherwise accept only when accesses are disjoint.
        auto address = substitute(write.index, axes, otherAxes);
        auto guard = substitute(write.guard, axes, otherAxes);
        for (auto &other : events.accesses) {
            if (other.name != write.name || &other == &write)
                continue;
            auto same = ctx.bool_val(axes.size() == other.axes.size());
            if (axes.size() == other.axes.size()) {
                for (size_t i = 0; i < axes.size(); ++i) {
                    if (!z3::eq(axes[i], other.axes[i])) {
                        same = ctx.bool_val(false);
                        break;
                    }
                    same = same && otherAxes[i] == other.axes[i];
                }
            }
            prove(z3::implies(guard && other.guard && address == other.index, same));
        }
        auto applies =
            substitute(write.guard, axes, ordinals) && substitute(write.index, axes, ordinals) == point;
        auto &element = initial.at(write.name).element;
        element = z3::ite(applies, substitute(*write.value, axes, ordinals), element).simplify();
        ++report.arrays;
        ++report.grids;
    }
    return initial;
}
