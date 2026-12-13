#include "common.hpp"
#include "simd.hpp"
#include <unordered_set>

struct Equal {
    bool operator()(string_view a, string_view b) const {
        return a.size() == b.size() &&
               equal_bytes(reinterpret_cast<const uint8_t *>(a.data()),
                           reinterpret_cast<const uint8_t *>(b.data()), a.size());
    }
};
using Clauses = std::unordered_set<string_view, std::hash<string_view>, Equal>;

// Reuse only CBMC's one-clause-per-line DIMACS format; the header variable count is not a logical constraint.
static bool clauses(string_view data, Clauses &set) {
    if (data.substr(0, 6) != "p cnf ") return false;
    auto pos = data.find('\n');
    if (pos == data.npos) return false;
    data.remove_prefix(pos+1);
    while (!data.empty()) {
        auto end = data.find('\n');
        if (end == data.npos) return false;
        auto line = data.substr(0, end);
        data.remove_prefix(end+1);
        if (line.empty() || line.front() == 'c') continue;
        if (line != "0" && (line.size() < 3 || line.substr(line.size()-2) != " 0"))
            return false;
        set.insert(line);
    }
    return !set.empty();
}

static bool contains(string_view current, string_view prior) {
    // Skip building clause sets on an exact match.
    if (Equal{}(current, prior)) return true;
    Clauses old, fresh;
    if (!clauses(prior, old) || !clauses(current, fresh)) return false;
    for (auto clause : old)
        if (!fresh.count(clause)) return false;
    return true;
}

int main(int argc, char **argv) try {
    if (argc != 2) throw runtime_error("usage: tmc-sat FILE.cnf");
    auto solver = program("cadical");
    fs::create_directories(".tmc");
    string slot = getenv("TMC_SLOT") ? getenv("TMC_SLOT") : "default";
    auto key = digest("cnf1" + digest(read_file(solver)) + digest(slot));
    fs::path file = fs::path(".tmc") / (key + ".unsat");
    string input = read_file(argv[1]);
    if (fs::exists(file)) {
        string record = read_file(file);
        if (record.size() > 64) {
            auto body = string_view(record).substr(64);
            if (record.substr(0,64) == digest(key + string(body)) && contains(input, body)) {
                std::cerr << "tmc: UNSAT reuse\n";
                std::cout << "s UNSATISFIABLE\n";
                return 20;
            }
        }
    }
    Temp snapshot(".tmc", ".cnf"), result(".tmc");
    snapshot.write(input);
    int rc = run({solver, "-q", snapshot.path}, result.path);
    auto output = read_file(result.path);
    if (rc == 20 && output == "s UNSATISFIABLE\n")
        publish(file, digest(key + input) + input);
    else if (rc != 10 || output.find("s SATISFIABLE\n") != 0)
        throw runtime_error("unexpected CaDiCaL response");
    std::cout << output;
    return rc;
} catch (const std::exception &e) {
    std::cerr << "tmc-sat: " << e.what() << '\n';
    return 2;
}
