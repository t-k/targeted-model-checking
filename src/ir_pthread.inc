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
    need(call.getType()->isIntegerTy(32),"pthread return type");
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
        access(a[0],8,false,true,false);
        s.mem.write(a[0],handle,pointerHandles);
        ok();
        workers.emplace_back();
        workers.back().clock = workers[id].clock;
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
    check(s.mem.valid(a[0],pointerHandles ? 64 : 40,8,true),"invalid mutex");
    auto &locks = threads.locks;
    if (name == "pthread_mutex_init") {
        need(a.size()==2 && concrete(a[1])==0,"mutex attributes");
        check(ctx.bool_val(!locks.count(key) || locks.at(key).destroyed),"mutex already initialized");
        locks[key] = {};
        ok();
        return;
    }
    if (!locks.count(key)) {
        // 通常の静的初期化子だけを受け付ける。
        need(pointerHandles && concrete(s.mem.read(a[0],8))==850045863,"mutex initializer");
        locks[key] = {};
    }
    auto &lock = locks.at(key);
    check(ctx.bool_val(!lock.destroyed),"destroyed mutex");
    if (name=="pthread_mutex_lock") {
        if (lock.owner) {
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
        lock.destroyed=true;
    } else
        throw std::domain_error("unsupported mutex operation");
    ok();
}
