inline void Executor::declareArray(const string &name) {
    require(std::isdigit((unsigned char)peek()[0]));
    auto length=atom(0).range.lo;
    require(length>0);
    expect("]");
    auto type=ctx.array_sort(ctx.bv_sort(32),ctx.bv_sort(32));
    auto element=z3::select(ctx.constant(("@array."+name).c_str(),type),slot());
    if (take("=")) {
        expect("{");
        element=bv(0);
        uint32_t i=0;
        do {
            require(i<length);
            auto v=expression().bits;
            element=z3::ite(slot()==bv(i++),v,element).simplify();
        } while (take(",") && peek()!="}");
        expect("}");
    }
    arrays.emplace(name,Array{uint32_t(length),element});
}

inline Value Executor::subscript(const string &name,unsigned depth) {
    expect("[");
    auto at=expression(-1,depth+1);
    expect("]");
    auto length=arrays.at(name).length;
    verify(z3::ult(at.bits,bv(length)),name+" bounds",at.range.hi<length);
    return at;
}

inline Value Executor::load(const string &name,const z3::expr &at) {
    if (recording)
        recording->accesses.push_back({name,at,path,std::nullopt});
    return {replace(arrays.at(name).element,slot(),at)};
}

inline void Executor::store(const string &name,const z3::expr &at,const z3::expr &value) {
    require(loopLevel<=1);
    if (recording)
        recording->accesses.push_back({name,at,path,value});
    auto &element=arrays.at(name).element;
    element=z3::ite(slot()==at,value,element).simplify();
}

template<class Prove>
inline Executor::Arrays Executor::summarize(Arrays initial,const Events &events,const z3::expr &k,Prove prove) {
    auto earlier=ctx.bv_const("@previous",32);
    for (auto &write:events.accesses) {
        if (!write.value)
            continue;
        require(!events.nested);
        auto at=[&](const z3::expr &i){return replace(write.index,k,i);};
        // 書き込み位置から反復番号を推定し、実際の全書き込みで元に戻ることを確認する。
        auto base=at(bv(0));
        uint64_t step;
        require(simplify(at(bv(1))-base).is_numeral_u64(step) && step);
        auto inv=inverse(uint32_t(step));
        auto ordinal=[&](const z3::expr &index) {
            auto delta=z3::lshr(index-base,bv(inv.shift));
            return simplify((delta*bv(inv.factor))&bv(inv.mask));
        };
        prove(z3::implies(write.guard,ordinal(write.index)==k));
        // 異なる反復で同じ要素に書く場合や、それ以前の書き込みを読む場合は要約しない。
        auto prior=replace(write.guard,k,earlier) && z3::ult(earlier,k);
        for (auto &other:events.accesses) {
            if (other.name!=write.name || &other==&write)
                continue;
            prove(z3::implies(prior && other.guard,at(earlier)!=other.index));
        }
        auto i=ordinal(slot());
        auto applies=replace(write.guard,k,i) && at(i)==slot();
        auto &element=initial.at(write.name).element;
        element=z3::ite(applies,replace(*write.value,k,i),element).simplify();
        ++report.arrays;
    }
    return initial;
}
