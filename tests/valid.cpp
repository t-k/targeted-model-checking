#include "ir_memory.hpp"
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>

int main(int argc,char **argv) {
    assert(argc==2);
    std::ifstream input(argv[1]);
    std::string pos,bytes,align,action,state,header;
    std::getline(input,header);
    const std::map<std::string,unsigned> offsets{{"before",3},{"start",4},{"odd",5},{"inside",8},{"end",12},{"beyond",13}};
    const std::map<std::string,unsigned> widths{{"zero",0},{"byte",1},{"word",4},{"large",UINT32_MAX}};
    const std::map<std::string,unsigned> aligns{{"one",1},{"two",2},{"four",4},{"eight",8}};
    z3::context c;
    auto word=[&](unsigned x) { return c.bv_val(x,32); };
    auto address=[&](unsigned id,unsigned lo,unsigned hi,unsigned off) {
        return z3::concat(z3::concat(word(hi),word(lo)),z3::concat(word(id),word(off))).simplify();
    };
    unsigned rows=0;
    while (input>>pos>>bytes>>align>>action>>state) {
        for (auto kind : {ir::Storage::Stack, ir::Storage::Heap}) {
            ir::Memory mem;
            auto base=mem.allocate(c.bv_val(16,64),kind,4);
            auto off=offsets.at(pos), n=widths.at(bytes), a=aligns.at(align);
            bool write=action=="write";
            auto p=address(1,4,12,off);
            bool fits=off>=4 && uint64_t(off)+n<=12 && a<=4 && off%a==0;
            assert(mem.valid(p,n,a,write).is_true()==fits);
            auto original=mem;
            if (state=="readonly")
                mem.object(base).readonly=true;
            else if (state!="active")
                mem.release(base);
            bool expected=fits && (state=="active" || (state=="readonly" && !write));
            auto concrete=mem.valid(p,n,a,write);
            assert(concrete.is_true()==expected && concrete.is_false()!=expected);
            auto width=c.bv_const("width",64);
            z3::solver solver(c);
            solver.add(width==c.bv_val(n,64));
            solver.add(mem.valid(p,width,a,write)!=concrete);
            assert(solver.check()==z3::unsat);
            assert(original.valid(p,n,a,write).is_true()==fits);
        }
        ++rows;
    }
    assert(rows);
    ir::Memory globals;
    auto g=globals.allocate(c.bv_val(24,64),ir::Storage::Global,8);
    auto large=globals;
    auto local=large.allocate(c.bv_val(17,128),ir::Storage::Stack,1);
    assert(large.valid(local,17,1,false).is_true());
    assert(large.valid(local,18,1,false).is_false());
    assert(globals.valid(local,1,1,false).is_false());
    for (const auto *m : {&globals,&large})
        assert(m->valid(g,24,8,true).is_true() && m->valid(g,25,8,true).is_false());
    ir::Memory mem;
    auto base=mem.allocate(c.bv_val(UINT32_MAX,64),ir::Storage::Stack,8);
    assert(mem.valid(base,UINT32_MAX,1,false).is_true());
    assert(mem.valid(address(1,0,UINT32_MAX,UINT32_MAX),1,1,false).is_false());
    assert(mem.valid(address(1,0,UINT32_MAX,UINT32_MAX),0,1,false).is_true());
    assert(mem.valid(base,c.bv_val(UINT64_MAX,64),1,false).is_false());
    assert(mem.valid(address(0,0,8,0),1,1,false).is_false());
    auto next=address(2,0,32,0);
    assert(mem.valid(next,1,1,false).is_false());
    auto size=c.bv_const("size",64);
    mem.allocate(size,ir::Storage::Heap,1);
    z3::solver solver(c);
    solver.add(mem.valid(next,1,1,false)!=(size!=0));
    assert(solver.check()==z3::unsat);
    auto copy=mem;
    auto choice=c.bool_const("choice");
    mem.release(z3::ite(choice,base,next));
    z3::solver branch(c);
    branch.add(mem.valid(base,1,1,false)!=(!choice));
    assert(branch.check()==z3::unsat);
    for (unsigned i=0;i<1024;++i) {
        auto p=address(1,i,i+4,i+1);
        assert(copy.valid(p,3,1,false).is_true() && copy.valid(p,4,1,false).is_false());
    }
    ir::Memory aliases;
    auto a = aliases.allocate(c.bv_val(8,64),ir::Storage::Heap,4);
    auto b = aliases.allocate(c.bv_val(8,64),ir::Storage::Heap,4);
    auto other = aliases.allocate(c.bv_val(8,64),ir::Storage::Heap,4);
    aliases.write(a,word(3));
    aliases.write(b,word(4));
    aliases.write(other,word(5));
    aliases.write(z3::ite(choice,a,b),word(6));
    assert(aliases.regions()[2].last);
    aliases.write(z3::ite(choice,b,c.bv_val(0,128)),word(7));
    auto second = address(1,0,8,4);
    aliases.write(z3::ite(choice,second,a),word(8));
    z3::solver values(c);
    values.add(aliases.read(a,4) != z3::ite(choice,word(6),word(8)) ||
               aliases.read(b,4) != z3::ite(choice,word(7),word(6)) ||
               aliases.read(other,4) != 5 || (choice && aliases.read(second,4) != 8));
    assert(values.check() == z3::unsat);
    for (unsigned extent : {3,4,8,16}) {
        ir::Memory heap;
        auto src = heap.allocate(c.bv_val(8,64),ir::Storage::Heap,8);
        heap.write(src,word(77));
        auto dest = heap.reallocate(src,c.bv_val(extent,64),c.bool_val(true),c.bool_val(false)).simplify();
        assert(bool(heap.regions().back().last) == (extent >= 4));
        if (extent >= 4) {
            assert(z3::eq(heap.regions().back().last->address,dest));
            assert(heap.read(dest,4).get_numeral_uint64()==77);
        }
    }
    ir::Memory fields;
    auto src = fields.allocate(c.bv_val(8,64),ir::Storage::Heap,8);
    fields.write(address(1,0,8,4),word(7));
    fields.reallocate(src,c.bv_val(8,64),c.bool_val(true),c.bool_val(false));
    assert(!fields.regions().back().last);
    // At any index, the prefix of the selected old region matches the new region's bytes and provenance tags.
    ir::Memory symbolic;
    auto oldSize=c.bv_const("old_size",32), newSize=c.bv_const("new_size",32);
    auto index=c.bv_const("index",32);
    auto ok=c.bool_const("success"), drop=c.bool_const("drop");
    auto left=symbolic.allocate(z3::zext(oldSize,32),ir::Storage::Heap,16);
    auto right=symbolic.allocate(c.bv_val(16,64),ir::Storage::Heap,16);
    symbolic.write(right,left,true);
    auto from=z3::ite(choice,left,right);
    auto result=symbolic.reallocate(from,z3::zext(newSize,32),ok,drop);
    auto &regions=symbolic.regions();
    auto &to=regions.back();
    auto inside=z3::ult(index,newSize) && z3::ult(index,z3::ite(choice,oldSize,word(16)));
    auto same=[&](auto field) {
        auto source=z3::ite(choice,regions[0].*field,regions[1].*field);
        return z3::select(to.*field,index)==z3::select(source,index);
    };
    z3::solver preservation(c);
    preservation.add(to.live!=ok || ((result!=0)!=ok) ||
        regions[0].live!=(!(choice && (ok || drop))) ||
        regions[1].live!=(!(!choice && (ok || drop))) ||
        (ok && inside && (!same(&ir::Object::bytes) || !same(&ir::Object::tags))));
    assert(preservation.check()==z3::unsat);
    auto extent = c.bv_const("extent",32);
    auto start = c.bv_const("start",32);
    auto parent = z3::concat(z3::concat(extent,word(0)),z3::concat(word(1),start));
    for (unsigned stride : {1,2,3,4,12}) {
        auto tail = ir::Memory::tail(parent,stride);
        z3::solver bounds(c);
        bounds.add(z3::ule(start,extent));
        bounds.add(tail.extract(95,64)!=start || tail.extract(63,0)!=parent.extract(63,0) ||
                   z3::ugt(tail.extract(127,96),extent) || z3::ult(tail.extract(127,96),start) ||
                   extent-tail.extract(127,96)!=z3::urem(extent-start,word(stride)) ||
                   z3::uge(extent-tail.extract(127,96),word(stride)));
        assert(bounds.check()==z3::unsat);
        auto fixed = ir::Memory::tail(address(1,1,17,4),stride);
        assert(fixed.extract(127,96).simplify().get_numeral_uint64()==4+13/stride*stride);
    }
    std::cout<<"Concrete and symbolic access checks passed "<<rows<<" rows\n";
}
