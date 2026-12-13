#include "ir_stack.hpp"
#include <cassert>
#include <llvm/AsmParser/Parser.h>
#include <llvm/IR/Module.h>
#include <llvm/Support/SourceMgr.h>

static void inspect(const std::string &body,bool saveOK,bool slotOK,bool loadOK) {
    llvm::LLVMContext context;
    llvm::SMDiagnostic diagnostic;
    auto module=llvm::parseAssemblyString(
        "declare ptr @llvm.stacksave.p0()\n"
        "declare void @llvm.stackrestore.p0(ptr)\n"
        "declare void @sink(ptr)\n"
        "declare ptr @llvm.threadlocal.address.p0(ptr)\n"
        "declare i64 @llvm.objectsize.i64.p0(ptr,i1,i1,i1)\n"
        "define void @f(ptr %other) {\n"
        "%slot = alloca ptr\n"
        "%mark = call ptr @llvm.stacksave.p0()\n"+body+"\nret void\n}",diagnostic,context);
    assert(module);
    auto &f=*module->getFunction("f");
    assert(!ir::savedStackValue(f.getArg(0)));
    assert(!ir::privateStackSlot(f.getArg(0)));
    for (auto &i:f.getEntryBlock()) {
        if (i.getName()=="mark") {
            assert(ir::privateStackSave(llvm::cast<llvm::CallInst>(i))==saveOK);
            assert(ir::savedStackValue(&i));
        }
        if (i.getName()=="slot") assert(ir::privateStackSlot(&i)==slotOK);
        if (i.getName()=="v") assert(ir::savedStackValue(&i)==loadOK);
        if (i.getName()=="othercall") assert(!ir::savedStackValue(&i));
        if (i.getName()=="bad") assert(!ir::privateStackSlot(&i));
    }
}

int main() {
    std::string store="store ptr %mark, ptr %slot\n";
    std::string load="%v = load ptr, ptr %slot\n";
    inspect("call void @llvm.stackrestore.p0(ptr %mark)",true,false,false);
    inspect(store+load+"call void @llvm.stackrestore.p0(ptr %v)",true,true,true);
    inspect(store+"call void @llvm.stackrestore.p0(ptr %mark)",true,true,false);
    inspect(store+"call void @sink(ptr %mark)",false,true,false);
    std::string restore="call void @llvm.stackrestore.p0(ptr %mark)\n";
    inspect(restore+"call void @sink(ptr %mark)\n"+restore,false,false,false);
    inspect(store+load+"call void @sink(ptr %v)",false,false,false);
    inspect(store+load+"%x = ptrtoint ptr %v to i64",false,false,false);
    inspect(store+"store ptr null, ptr %slot",false,false,false);
    inspect(store+"call void @sink(ptr %slot)",false,false,false);
    inspect(store+"%x = load i64, ptr %slot",false,false,false);
    inspect("call void @sink(ptr %mark)",false,false,false);
    inspect("store ptr %mark, ptr %other",false,false,false);
    inspect("store ptr %other, ptr %mark",false,false,false);
    inspect("%bad = alloca i64\nstore ptr %mark, ptr %bad",false,false,false);
    inspect("%bad = alloca ptr, i64 undef\nstore ptr %mark, ptr %bad",false,false,false);
    inspect(load+"call void @llvm.stackrestore.p0(ptr %v)",true,false,false);
    inspect("%othercall = call i64 @llvm.objectsize.i64.p0(ptr %mark,i1 false,i1 false,i1 false)",false,false,false);
    inspect("%othercall = call ptr @llvm.threadlocal.address.p0(ptr %other)\nstore ptr %othercall, ptr %slot",true,false,false);
    inspect("store ptr %mark, ptr %mark",false,false,false);
    for (uint64_t count=0;count<8;++count) {
        for (uint64_t mark=0;mark<=10;++mark) {
            std::vector<unsigned> local,released;
            for (unsigned i=0;i<count;++i) local.push_back(i*2+1);
            auto saved=local;
            auto token=mark;
            if (mark>1 && mark<=count+1) token|=uint64_t(saved.at(mark-2)+1)<<32;
            if (mark==count+1) assert(ir::stackToken(local)==token);
            auto ok=ir::restoreStack(local,token,[&](unsigned i){
                assert(released.size()<count);
                released.push_back(i);
            });
            assert(ok==(mark>0 && mark<=count+1));
            auto keep=ok?mark-1:count;
            assert(local.size()==keep && released.size()==count-keep);
            for (unsigned i=0;i<keep;++i) assert(local[i]==saved[i]);
            for (unsigned i=0;i<released.size();++i) assert(released[i]==saved[count-1-i]);
        }
    }
    std::vector<unsigned> outer{1,3}, child{1};
    auto stale=ir::stackToken(outer);
    outer.back()=4;
    outer.push_back(5);
    for (uint64_t token: {stale,uint64_t(0x100000001),uint64_t(2)}) {
        assert(!ir::restoreStack(outer,token,[](unsigned){assert(false);}));
        assert((outer==std::vector<unsigned>{1,4,5}));
    }
    outer.pop_back();
    auto copied=outer;
    assert(ir::restoreStack(copied,1,[](unsigned){}));
    assert(copied.empty() && outer.size()==2 && child.size()==1);
    assert(!ir::restoreStack(outer,UINT64_MAX,[](unsigned){assert(false);}));
}
