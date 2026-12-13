// 各スレッドは次の共有操作まで進む。待機中の呼び出しは再開時に条件を再確認する。
bool Machine::schedule() {
    if (seen.duplicate(s)) {
        ++revisits;
        return false;
    }
    auto &threads = s.threads;
    std::optional<unsigned> first;
    for (unsigned i=0;i<threads.workers.size();++i) {
        if (!threads.ready(i))
            continue;
        if (!first) {
            first = i;
            continue;
        }
        need(pending.size()<2048,"path budget");
        pending.push_back(s);
        auto &next = pending.back();
        next.threads.select(i,next.frames);
        ++alternatives;
    }
    if (!first) {
        check(ctx.bool_val(false),"thread deadlock");
        return false;
    }
    threads.select(*first,s.frames);
    return true;
}

void Machine::pthreadCall(const CallInst &call, StringRef name, const std::vector<expr> &a) {
    auto &threads = s.threads;
    auto &workers = threads.workers;
    auto id = threads.active;
    constexpr uint64_t base = uint64_t(1)<<62;
    if (name=="pthread_self") {
        need(a.empty() && bits(call.getType())==(pointerHandles ? 128u : 64u),"self signature");
        bind(&call,bv(base+id,bits(call.getType())));
        return;
    }
    if (name=="pthread_exit") {
        need(id && a.size()==1 && width(a[0])==128,"thread exit");
        for (auto &fr : s.frames)
            for (auto &p : fr.locals)
                s.mem.release(p);
        s.frames.clear();
        workers[id].result=a[0];
        return;
    }
    need(call.getType()->isIntegerTy(32),"pthread return type");
    if (name=="pthread_equal") {
        need(a.size()==2 && width(a[0])==width(a[1]),"equal signature");
        bind(&call,resize(bit(a[0]==a[1]),32));
        return;
    }
    auto ok = [&]{ bind(&call,bv(0,32)); };
    if (name == "pthread_create") {
        need(a.size()==4 && width(a[0])==128 && width(a[3])==128 && concrete(a[1])==0,
             "thread attributes");
        need(workers.size()<Clock::capacity,"thread budget");
        Function *target = nullptr;
        for (auto *f : targets)
            if ((a[2]==code.at(f)).simplify().is_true())
                target = f;
        need(target && target->arg_size()==1 && target->getArg(0)->getType()->isPointerTy() &&
             target->getReturnType()->isPointerTy(),"thread entry");
        check(s.mem.valid(a[0],8,8,true),"thread handle");
        auto handle = bv(base+workers.size(), pointerHandles ? 128 : 64);
        // 子が引き継ぐのは作成前の履歴だけ。作成側の出力先は別の共有書込みとして扱う。
        workers.emplace_back();
        workers.back().clock = workers[id].clock;
        access(a[0],8,false,true,false);
        s.mem.write(a[0],handle,pointerHandles);
        ok();
        workers.back().paused.swap(s.frames);
        push(target,nullptr,{a[3]});
        workers.back().paused.swap(s.frames);
        return;
    }
    if (name == "pthread_join") {
        need(a.size()==2 && width(a[0])==(pointerHandles ? 128u : 64u) && width(a[1])==128,
             "join signature");
        auto child = concrete(a[0])-base;
        check(ctx.bool_val(child>0 && child<workers.size() && child!=id),"invalid join");
        auto &w = workers.at(child);
        check(ctx.bool_val(!w.joined),"already joined");
        if (!w.result) {
            workers[id].joining = child;
            frame().pc = &call;
            return;
        }
        workers[id].clock.acquire(w.clock);
        if (concrete(a[1].extract(63,0))!=0) {
            check(s.mem.valid(a[1],8,8,true),"join output");
            access(a[1],8,false,true,false);
            s.mem.write(a[1],*w.result,true);
        }
        w.joined = true;
        ok();
        return;
    }
    need(name.starts_with("pthread_mutex_") && !a.empty() && width(a[0])==128,
         "unsupported pthread operation");
    auto key = concrete(a[0].extract(63,0));
    check(s.mem.valid(a[0],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),true),"invalid mutex");
    // Clangはホスト向けに翻訳する。初期化子は同じホストのヘッダから取得する。
    auto initialized = [&](bool allowZero) {
        static const pthread_mutex_t initial = PTHREAD_MUTEX_INITIALIZER;
        auto bytes = reinterpret_cast<const unsigned char *>(&initial);
        bool nonzero = false;
        for (size_t i=0;i<sizeof(initial);++i) {
            nonzero |= bytes[i]!=0;
            auto byte = s.mem.read((a[0]+bv(i,128)).simplify(),1);
            if (!(byte==bv(bytes[i],8)).simplify().is_true())
                return false;
        }
        return nonzero || allowZero;
    };
    auto &locks = threads.locks;
    if (name == "pthread_mutex_init") {
        need(a.size()==2 && concrete(a[1])==0,"mutex attributes");
        bool fresh = locks.count(key) ? locks.at(key).destroyed : !initialized(false);
        check(ctx.bool_val(fresh),"mutex already initialized");
        locks[key] = {};
        ok();
        return;
    }
    if (!locks.count(key)) {
        // 通常の静的初期化子だけを受け付ける。
        need(initialized(true),"mutex initializer");
        locks[key] = {};
    }
    auto &lock = locks.at(key);
    check(ctx.bool_val(!lock.destroyed),"destroyed mutex");
    if (name=="pthread_mutex_lock" || name=="pthread_mutex_trylock") {
        if (lock.owner) {
            if (name=="pthread_mutex_trylock") {
                bind(&call,bv(EBUSY,32));
                return;
            }
            workers[id].locking=key;
            frame().pc=&call;
            return;
        }
        workers[id].clock.acquire(lock.released);
        lock.owner=id;
    } else if (name=="pthread_mutex_unlock") {
        check(ctx.bool_val(lock.owner==id),"mutex not owned");
        lock.released=workers[id].clock;
        lock.owner.reset();
    } else if (name=="pthread_mutex_destroy") {
        check(ctx.bool_val(!lock.owner),"destroying locked mutex");
        for (auto &worker : workers)
            check(ctx.bool_val(worker.locking!=key),"destroying awaited mutex");
        lock.destroyed=true;
    } else
        throw std::domain_error("unsupported mutex operation");
    ok();
}
