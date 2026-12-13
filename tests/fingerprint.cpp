#include "ir_identity.hpp"
#include <cassert>
#include <algorithm>
#include <map>

constexpr size_t unit = 1<<20;
static string reference(const string &data) {
    if (data.size()<4*unit)
        return digest(data);
    string all;
    for (size_t i=0;i<data.size();i+=unit)
        all += digest(string_view(data).substr(i,unit));
    return "chunks-v1:"+digest(std::to_string(data.size())+":"+all);
}

int main(int argc,char **argv) {
    assert(argc==2);
    std::ifstream rows(argv[1]);
    string header,length,change,content;
    std::getline(rows,header);
    std::map<string,size_t> sizes{{"small",4*unit-1},{"exact",4*unit},{"tail",4*unit+1},{"many",18*unit+13}};
    unsigned count=0;
    Temp f(".");
    while (rows>>length>>change>>content) {
        string data(sizes.at(length),0);
        if (content=="sequence")
            for (size_t i=0;i<data.size();++i)
                data[i]=char(i%251);
        data[unit]=char(91);
        auto verify=[&] {
            f.write(data);
            auto stamp=ir::engineStamp(f.path,"8");
            assert(stamp==reference(data)+digest(Z3_get_full_version())+digest("8"));
            return stamp;
        };
        auto prior=verify();
        if (change=="append")
            data.push_back(0);
        else if (change=="reorder")
            std::swap_ranges(data.begin(),data.begin()+unit,data.begin()+unit);
        else
            data[change=="last" ? data.size()-1 : change=="split" ? unit : 0]^=1;
        assert(verify()!=prior);
        ++count;
    }
    assert(count);
    fs::remove(f.path);
    for (const auto &path : {f.path,fs::path(".")}) {
        bool failed=false;
        try { (void) ir::engineStamp(path,"8"); } catch (const std::exception &) { failed=true; }
        assert(failed);
    }
    std::cout<<"Fingerprint reference and changes passed "<<count<<" rows\n";
}
