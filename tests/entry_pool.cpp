#include "entry_pool.hpp"
#include <cassert>
#include <iostream>
#include <map>

using entry_pool::Pool;
using entry_pool::Result;

static std::string kind(const std::map<size_t, Result> &got, size_t items) {
    return got.size() == items ? "all" : "some";
}
int main() {
    // Replies larger than a pipe buffer, empty replies, and binary data arrive intact, exactly once per item.
    for (size_t workers : {1, 2, 3, 8}) {
        for (size_t items : {1, 2, 7, 40}) {
            std::map<size_t, Result> got;
            auto text = [](size_t item) { return std::string(item % 3 ? item * 9973 : 0, static_cast<char>(item)); };
            Pool pool;
            assert(pool.start(workers, items, [&](size_t item) {
                return Result{item, item % 2 ? 10 : 124, text(item)};
            }));
            assert(pool.collect([&](const Result &r) { assert(got.emplace(r.item, r).second); }));
            assert(kind(got, items) == "all");
            for (auto &[item, r] : got)
                assert(r.status == (item % 2 ? 10 : 124) && r.text == text(item));
        }
    }
    // A slow item occupies one worker only.
    {
        std::vector<size_t> order;
        Pool pool;
        assert(pool.start(2, 6, [](size_t item) {
            if (!item)
                ::usleep(300000);
            return Result{item, 0, ""};
        }));
        assert(pool.collect([&](const Result &r) { order.push_back(r.item); }));
        assert(order.size() == 6 && order.back() == 0);
    }
    // A tool failure in any worker fails the batch.
    {
        Pool pool;
        assert(pool.start(3, 9, [](size_t item) { return Result{item, item == 4 ? 2 : 0, "x"}; }));
        assert(!pool.collect([](const Result &) {}));
    }
    // A worker that dies, throws, or exits early must never look like a finished one.
    for (int how : {0, 1, 2}) {
        std::map<size_t, Result> got;
        Pool pool;
        assert(pool.start(2, 6, [&](size_t item) {
            if (item == 3 && how == 0)
                ::raise(SIGKILL);
            if (item == 3 && how == 1)
                throw std::runtime_error("worker");
            if (item == 3)
                ::_exit(7);
            return Result{item, 0, std::string(100000, 'y')};
        }));
        bool failed = false;
        try {
            pool.collect([&](const Result &r) { got.emplace(r.item, r); });
        } catch (const std::runtime_error &) {
            failed = true;
        }
        assert(failed && !got.count(3) && kind(got, 6) == "some");
    }
    // Abandoned workers are stopped and reaped.
    {
        Pool pool;
        assert(pool.start(2, 2, [](size_t item) {
            ::sleep(60);
            return Result{item, 0, ""};
        }));
    }
    assert(::waitpid(-1, nullptr, WNOHANG) == -1 && errno == ECHILD);
    std::cout << "Entry pool checks passed\n";
}
