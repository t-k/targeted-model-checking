#include "ir_cache.hpp"
#include <cassert>

int main() {
    fs::create_directories(".tmc");
    Temp engine(".tmc");
    engine.write("test");
    string hash(64, 'a');
    auto test = [&](string line, bool expected, string bound = "8", string entry = "check") {
        auto original = line;
        assert(ir::acceptSlice(line, ir::engineStamp(engine.path,bound), entry) == expected);
        assert(line == (expected ? original.substr(0, original.find('\n') + 1) : original));
    };
    string hit = "HIT check\n" + hash + "\n";
    string preview = "PASS check\n"+hash+"\n";
    assert(ir::acceptSlice(preview,ir::engineStamp(engine.path,"8"),"check",false));
    assert(preview=="PASS check\n");
    test(hit, false);
    test("PASS check", false);
    test("PASS wrong\n" + hash + "\n", false);
    test("FAIL check\n" + hash + "\n", false);
    test("PASS check\n" + hash + "0", false);
    test("PASS check\n" + hash + "0\n", false);
    test("PASS check\n" + hash.substr(1) + "\n", false);
    test("PASS check\n" + hash.substr(1) + "g\n", false);
    test(hit, false);
    test("PASS check\n" + hash + "\n", true);
    test(hit, true);
    test(hit, false, "9");
    test("HIT other\n" + hash + "\n", false, "8", "other");
    test("HIT check\n" + string(64, 'b') + "\n", false);
    auto key = ir::sliceKey(ir::engineStamp(engine.path,"8"), "check", hash);
    assert(key==digest("slice-v1"+digest("test")+digest(Z3_get_full_version())+digest("8:steps=250000:paths=2048:objects=65536:query=400000000:induct=4000000:spurious=unlimited:strict_subobject=0")+digest("check")+hash));
    // A result found under one limit must not be reused under another; malformed values mean the default.
    auto plain = ir::engineStamp(engine.path,"8");
    for (string name : {"TMC_MAX_SPURIOUS_WAKEUPS", "TMC_QUERY_RLIMIT", "TMC_INDUCT_RLIMIT"}) {
        string previous = plain;
        for (auto value : {"0", "1", "2"}) {
            setenv(name.c_str(), value, 1);
            auto limited = ir::engineStamp(engine.path,"8");
            assert(limited != plain && limited != previous);
            previous = limited;
        }
        for (auto value : {"", "-1", "01", "x", "1000000000"}) {
            setenv(name.c_str(), value, 1);
            assert(ir::engineStamp(engine.path,"8") == plain);
        }
        unsetenv(name.c_str());
    }
    engine.write("changed");
    test(hit, false);
    engine.write("test");
    auto record = fs::path(".tmc") / (key + ".slice");
    publish(record, "broken");
    test(hit, false);
    fs::remove(record);
    // Qualified verdict markers must authenticate the qualifier and reject mismatches.
    string qhash(64, 'c');
    test("PASS check ()\n" + qhash + "\n", false);
    test("PASS check (garbage)\n" + qhash + "\n", false);
    test("PASS check (bounded, unwind=0)\n" + qhash + "\n", false);
    test("PASS check (vacuous)\n" + qhash + "\n", true);
    test("HIT check (vacuous)\n" + qhash + "\n", true);
    test("HIT check (inductive)\n" + qhash + "\n", false);
    test("HIT check\n" + qhash + "\n", false);
    auto qkey = ir::sliceKey(ir::engineStamp(engine.path, "8"), "check", qhash);
    fs::remove(fs::path(".tmc") / (qkey + ".slice"));
}
