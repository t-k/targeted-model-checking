#include "pulse_cache.hpp"
#include <cassert>

int main() {
    using namespace pal_contract;
    char tmp[] = "check.XXXXXX";
    auto path = mkdtemp(tmp);
    assert(path);
    auto base = fs::canonical(path);
    auto dir = base/"current";
    auto marker = dir/"complete";
    string first = "Pulse.Lib.C.Palow.Array.fst.checked";
    string second = "Pulse.Lib.C.Palow.Word.fst.checked";
    auto sign = [&](string data) { publish(marker,digest("current"+data)); };
    auto entry = [](string name) { return digest(name)+digest("ok"); };
    assert(!checkedLibrary({}) && !checkedLibrary(dir));
    fs::create_symlink(dir,dir);
    assert(!checkedLibrary(dir));
    assert(!checkedLibrary(dir/"nested"));
    fs::remove(dir);
    fs::create_directory(dir);
    assert(!checkedLibrary(dir));
    sign("");
    assert(!checkedLibrary(dir));
    for (string name : {"xPulse.Lib.C.Palow.F.checked","Pulse.Lib.C.Palow.F.fst","other.checked"}) {
        publish(dir/name,"ok");
        sign(entry(name));
        assert(!checkedLibrary(dir));
        fs::remove(dir/name);
    }
    publish(dir/second,"ok");
    sign(entry(second));
    assert(checkedLibrary(dir));
    fs::create_directory(dir/"complete.tmp");
    assert(!checkedLibrary(dir));
    fs::remove(dir/"complete.tmp");
    fs::create_directory(dir/first);
    assert(!checkedLibrary(dir));
    fs::remove(dir/first);
    publish(base/"file","ok");
    fs::create_symlink(base/"file",dir/first);
    sign(entry(first)+entry(second));
    assert(!checkedLibrary(dir));
    fs::remove(dir/first);
    publish(dir/first,"ok");
    assert(checkedLibrary(dir));
    fs::create_directory(base/"alias");
    fs::create_directory_symlink(dir,base/"alias/current");
    assert(!checkedLibrary(base/"alias/current"));
    fs::rename(marker,base/"saved");
    fs::create_symlink(base/"saved",marker);
    assert(!checkedLibrary(dir));
    fs::remove(marker);
    assert(!checkedLibrary(dir));
    fs::rename(base/"saved",marker);
    publish(dir/first,"bad");
    assert(!checkedLibrary(dir));
    auto cwd = fs::current_path();
    fs::current_path(base);
    fs::create_directories("pulse/sub");
    fs::create_directory(".tmc");
    auto tool = base/"fstar.exe";
    publish(tool,"#!/bin/sh\necho v1\n");
    fs::permissions(tool,fs::perms::owner_all);
    setenv("PATH",base.c_str(),1);
    auto lib = base/"pulse/sub/Test.fst";
    publish(lib,"test");
    assert(environmentKey(base)==digest(digest("v1\n")+digest(tool.string())+
           digest(read_file(tool))+digest(lib.string())+digest("test")));
    publish(tool,"#!/bin/sh\nexit 1\n");
    fs::permissions(tool,fs::perms::owner_all);
    try {
        environmentKey(base);
        assert(false);
    } catch (const runtime_error &e) {
        assert(string(e.what())=="F* version");
    }
    fs::current_path(cwd);
    fs::remove_all(base);
}
