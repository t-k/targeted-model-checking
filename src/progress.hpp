#pragma once
#include "ir_driver.hpp"
#include "verdict_json.hpp"
#include <algorithm>
#include <optional>
#include <string>
#include <vector>

// Recover finished verdicts after the supervisor stopped a worker at the global deadline.
namespace progress {
struct Settled {
    std::vector<verdict::Outcome> outcomes; // In command-line order.
    std::vector<bool> printed;              // Whether the worker already wrote the entry's text report.
    int status = 124;
};

inline Settled settleAfterTimeout(const fs::path &file, const verdict::Policy &policy) {
    std::vector<string> plan;
    std::vector<verdict::Outcome> done;
    std::vector<bool> printed;
    std::optional<ir::Batch> batch;
    string engine = "llvm";
    for (auto &event : verdict::Journal::read(file)) {
        auto tag = event.front();
        event.erase(event.begin());
        if (tag == "plan") {
            plan = std::move(event);
        } else if (tag == "stage" && event.size() == 1) {
            // Results of an engine that gave up on the translation unit are superseded by the next engine.
            if (engine == "native") {
                done.clear();
                printed.clear();
            }
            engine = event[0];
        } else if (tag == "batch") {
            batch = ir::Batch::decode(event);
        } else if (tag == "done") {
            if (auto outcome = verdict::Outcome::decode(event)) {
                done.push_back(std::move(*outcome));
                printed.push_back(false);
            }
        } else if (tag == "printed" && !printed.empty()) {
            // The native engine journals verdicts before printing them, so match by name.
            for (size_t i = 0; i < done.size(); ++i)
                if (!printed[i] && done[i].record.entry == event.at(0)) {
                    printed[i] = true;
                    break;
                }
        }
    }
    if (batch)
        batch->settleFinished(plan, policy, done);
    printed.resize(done.size(), false);

    Settled result;
    std::vector<bool> used(done.size(), false);
    for (const auto &entry : plan) {
        size_t at = 0;
        while (at < done.size() && (used[at] || done[at].record.entry != entry))
            ++at;
        if (at < done.size()) {
            used[at] = true;
            result.outcomes.push_back(std::move(done[at]));
            result.printed.push_back(printed[at]);
        } else {
            verdict::Outcome missing;
            missing.status = 124;
            missing.record = {entry, "UNKNOWN", engine, false, "none", "unknown", "timeout", policy.unwindBound,
                              "global timeout exceeded"};
            missing.text = "UNKNOWN " + entry + " (global timeout exceeded)\n";
            result.outcomes.push_back(std::move(missing));
            result.printed.push_back(false);
        }
        result.status = verdict::mergeStatus(result.status, result.outcomes.back().status);
    }
    return result;
}
} // namespace progress
