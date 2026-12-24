// Each thread runs until its next shared operation; blocked calls recheck their condition on resume.
// False when this path is abandoned: an equal state is already being explored, or no execution can be in this one.
bool Machine::schedule() {
    s.threads.forgetObserved();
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
        need(pending.size()<maxPaths,"path budget");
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

// An unsignaled timed wait that returns 0 woke up spuriously. Separate that outcome from the timeout so that only it
// counts toward the limit, and drop it once the limit is reached.
void Machine::limitTimedWakeup(const CallInst &call) {
    auto &w = s.threads.workers[s.threads.active];
    auto spurious = (s.guard && *w.timedResult==0).simplify();
    if (!possible(spurious))
        return;
    auto expired = (s.guard && *w.timedResult!=0).simplify();
    if (w.spuriousWakeups>=*spuriousLimit) {
        spuriousPruned = true;
        if (!possible(expired))
            throw Infeasible{};
        s.guard = expired;
        return;
    }
    if (possible(expired)) {
        need(pending.size()<maxPaths,"path budget");
        pending.push_back(s);
        auto &other = pending.back();
        other.guard = expired;
        other.reschedule = other.threads.workers.size()>1;
        auto &waiter = other.threads.workers[other.threads.active];
        other.frames.back().values.insert_or_assign(&call,bv(ETIMEDOUT,32));
        waiter.waiting.reset();
        waiter.timedResult.reset();
        waiter.unsignaled = false;
    }
    s.guard = spurious;
    ++w.spuriousWakeups;
}

void Machine::pthreadCall(const CallInst &call, StringRef name, const std::vector<expr> &arguments) {
    auto a = arguments;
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
        for (auto &fr : s.frames) {
            if (fr.onceFinish) {
                auto &once = threads.onces.at(*fr.onceFinish);
                once.doneClock.acquire(workers[id].clock);
                once.state = 0;
                once.owner.reset();
            }
            for (auto &p : fr.locals)
                s.mem.release(p);
        }
        s.frames.clear();
        finishWorker(a[0]);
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
        // The child inherits only pre-creation history; writing the thread handle is a separate shared write.
        workers.emplace_back();
        startTls(workers.size()-1);
        workers.back().clock = workers[id].clock;
        access(a[0],8,false,true,false);
        writeMem(a[0],handle,pointerHandles);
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
        auto output = settled(a[1].extract(63,0));
        need(output.has_value(),"unsupported symbolic join output address");
        if (concrete(*output)!=0) {
            check(s.mem.valid(a[1],8,8,true),"join output");
            access(a[1],8,false,true,false);
            writeMem(a[1],*w.result,true);
        }
        w.joined = true;
        ok();
        return;
    }
    need((name.starts_with("pthread_mutex_") || name.starts_with("pthread_cond_") ||
          name.starts_with("pthread_rwlock_") || name == "pthread_once") &&
             !a.empty() && width(a[0])==128,
         "unsupported pthread operation: " + name.str());
    // Objects are identified by address. An allocation result is still a choice between success and NULL here, so
    // reject every invalid address first and then require the path condition to leave a single one.
    auto locate = [&](expr &p, unsigned size, unsigned align, const char *why) {
        if (p.extract(63,0).simplify().is_numeral())
            return;
        check(s.mem.valid(p,size,align,true),why);
        auto address = settled(p);
        need(address.has_value(),"unsupported symbolic synchronization object address");
        p = *address;
    };
    bool resumed = name.ends_with("wait") && workers[id].relock; // The condition may be gone by now.
    if (name.starts_with("pthread_mutex_"))
        locate(a[0],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),"invalid mutex");
    else if (name.starts_with("pthread_rwlock_"))
        locate(a[0],sizeof(pthread_rwlock_t),alignof(pthread_rwlock_t),"invalid rwlock");
    else if (name == "pthread_once")
        locate(a[0],sizeof(pthread_once_t),alignof(pthread_once_t),"invalid once_t");
    else if (!resumed)
        locate(a[0],sizeof(pthread_cond_t),alignof(pthread_cond_t),"invalid condition");
    if (name.starts_with("pthread_cond_") && name.ends_with("wait") && a.size()>1 && width(a[1])==128)
        locate(a[1],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),"invalid mutex");
    auto key = resumed ? 0 : concrete(a[0].extract(63,0));
    // Clang compiles for the host, so match initializers from the same host headers.
    auto initialized = [&](const auto &initial,bool allowZero) {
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
    if (name == "pthread_once") {
        need(a.size() == 2 && width(a[1]) == 128, "once signature");
        check(s.mem.valid(a[0], sizeof(pthread_once_t), alignof(pthread_once_t), true), "invalid once_t");
        uint64_t objId = concrete(a[0].extract(63, 32));
        check(ctx.bool_val(objId > 0 && objId <= s.mem.regions().size() &&
                           s.mem.regions()[objId - 1].storage == Storage::Global),
              "pthread_once non-static storage");
        static const pthread_once_t initial = PTHREAD_ONCE_INIT;
        if (!threads.onces.count(key)) {
            need(initialized(initial, true), "once initializer");
            threads.onces[key];
        }
        auto &once = threads.onces.at(key);
        if (once.state == 2) {
            workers[id].clock.acquire(once.doneClock);
            ok();
            return;
        }
        if (once.state == 1) {
            check(ctx.bool_val(once.owner != id), "recursive pthread_once");
            workers[id].onceWaiting = key;
            frame().pc = &call;
            return;
        }
        Function *target = nullptr;
        for (auto *f : targets)
            if ((a[1] == code.at(f)).simplify().is_true())
                target = f;
        need(target && target->arg_size() == 0 && target->getReturnType()->isVoidTy(), "once routine");
        workers[id].clock.acquire(once.doneClock);
        once.state = 1;
        once.owner = id;
        push(target, &call, {});
        frame().onceFinish = key;
        return;
    }
    if (name.starts_with("pthread_rwlock_")) {
        check(s.mem.valid(a[0], sizeof(pthread_rwlock_t), alignof(pthread_rwlock_t), true), "invalid rwlock");
        static const pthread_rwlock_t initial = PTHREAD_RWLOCK_INITIALIZER;
        if (name == "pthread_rwlock_init") {
            need(a.size() == 2 && concrete(a[1]) == 0, "rwlock attributes");
            bool isFresh = threads.rwlocks.count(key) ? threads.rwlocks.at(key).destroyed : !initialized(initial, false);
            check(ctx.bool_val(isFresh), "rwlock already initialized");
            threads.rwlocks[key] = {};
            ok();
            return;
        }
        if (!threads.rwlocks.count(key)) {
            need(initialized(initial, true), "rwlock initializer");
            threads.rwlocks[key] = {};
        }
        auto &rw = threads.rwlocks.at(key);
        check(ctx.bool_val(!rw.destroyed), "destroyed rwlock");
        need(a.size() == 1, "rwlock signature");
        uint32_t op = name == "pthread_rwlock_rdlock"     ? 0u
                    : name == "pthread_rwlock_tryrdlock"  ? 1u
                    : name == "pthread_rwlock_wrlock"     ? 2u
                    : name == "pthread_rwlock_trywrlock"  ? 3u
                    : name == "pthread_rwlock_unlock"     ? 4u
                    : name == "pthread_rwlock_destroy"    ? 5u : 6u;
        need(op <= 5u, "unsupported rwlock operation");
        uint32_t action = TmcCore_rwlockAction(
            op, rw.writer.has_value(), rw.writer == id, rw.totalReaders(), rw.selfReaders(id));
        if (action == 3u) {
            check(ctx.bool_val(false),
                  op == 4u ? "rwlock unlock without ownership"
                : op == 5u ? "destroy locked rwlock"
                           : "rwlock self deadlock");
            return;
        }
        if (action == 2u) {
            bind(&call, bv(EBUSY, 32));
            return;
        }
        if (action == 1u) {
            if (op == 0u)
                workers[id].rwRdLocking = key;
            else
                workers[id].rwWrLocking = key;
            frame().pc = &call;
            return;
        }
        if (op == 0u || op == 1u) {
            workers[id].clock.acquire(rw.writeReleased);
            ++rw.readers[id];
        } else if (op == 2u || op == 3u) {
            workers[id].clock.acquire(rw.writeReleased);
            workers[id].clock.acquire(rw.readReleased);
            rw.writer = id;
        } else if (op == 4u) {
            if (rw.writer == id) {
                rw.writeReleased.acquire(workers[id].clock);
                rw.writer.reset();
            } else {
                rw.readReleased.acquire(workers[id].clock);
                auto it = rw.readers.find(id);
                if (--it->second == 0)
                    rw.readers.erase(it);
            }
        } else {
            rw.destroyed = true;
        }
        ok();
        return;
    }
    if (name.starts_with("pthread_cond_")) {
        auto &w = workers[id];
        bool timed = name=="pthread_cond_timedwait";
        bool wait = timed || name=="pthread_cond_wait";
        if (wait)
            need(a.size()==(timed ? 3u : 2u) && width(a[1])==128 && (!timed || width(a[2])==128),
                 "condition wait signature");
        if (wait && w.relock) {
            // A signaled waiter still reacquires the original mutex even if the condvar was destroyed.
            check(s.mem.valid(a[1],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),true),"invalid mutex");
            auto &lock = threads.locks.at(*w.relock);
            check(ctx.bool_val(!lock.destroyed && !lock.owner),"invalid reacquisition");
            w.clock.acquire(lock.released);
            lock.owner=id;
            w.relock.reset();
            if (timed) {
                // Spurious wakeups or races between signal and timeout can occur right before reacquisition; keep both.
                need(w.timedResult.has_value(),"missing timed wait result");
                if (spuriousLimit && w.unsignaled)
                    limitTimedWakeup(call);
                bind(&call,*w.timedResult);
                w.waiting.reset();
                w.timedResult.reset();
                w.unsignaled=false;
            } else {
                w.unsignaled=false;
                ok();
            }
            return;
        }
        check(s.mem.valid(a[0],sizeof(pthread_cond_t),alignof(pthread_cond_t),true),"invalid condition");
        static const pthread_cond_t initial = PTHREAD_COND_INITIALIZER;
        auto &destroyed = threads.destroyedConditions;
        if (name=="pthread_cond_init") {
            need(a.size()==2 && concrete(a[1])==0,"condition attributes");
            bool fresh=destroyed.count(key) ? destroyed.at(key) : !initialized(initial,false);
            check(ctx.bool_val(fresh),"condition already initialized");
            destroyed[key]=false;
            ok();
            return;
        }
        if (!destroyed.count(key)) {
            need(initialized(initial,true),"condition initializer");
            destroyed[key]=false;
        }
        check(ctx.bool_val(!destroyed.at(key)),"destroyed condition");
        static_assert(Clock::capacity<=32);
        uint32_t mask=0;
        for (unsigned i=0;i<workers.size();++i)
            if (workers[i].waiting==key)
                mask |= 1u<<i;
        if (wait) {
            check(s.mem.valid(a[1],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),true),"invalid mutex");
            auto mutex=concrete(a[1].extract(63,0));
            auto &locks=threads.locks;
            check(ctx.bool_val(locks.count(mutex) && locks.at(mutex).owner==id),"mutex not owned");
            for (auto &other : workers)
                if (other.waiting==key)
                    check(ctx.bool_val(other.relock==mutex),"condition bound to different mutex");
            if (timed) {
                // Read the deadline once on entry and reuse the recorded result upon reacquisition.
                static_assert(sizeof(timespec::tv_sec)==8 && sizeof(timespec::tv_nsec)==8);
                check(s.mem.valid(a[2],sizeof(timespec),alignof(timespec),false),"invalid deadline");
                access(a[2],sizeof(timespec),true,false,false);
                auto field = [&](size_t offset) {
                    auto ptr = (a[2]+bv(offset,128)).simplify();
                    return s.mem.load(ptr,8,false,[&](auto pred,auto why){ limit(pred,why); },&forwarded);
                };
                auto sec = field(offsetof(timespec,tv_sec)), ns = field(offsetof(timespec,tv_nsec));
                uint64_t seconds,nanos;
                auto positive = ctx.bool_val(true);
                auto invalid = z3::uge(ns,bv(1000000000));
                if (sec.is_numeral_u64(seconds) && ns.is_numeral_u64(nanos)) {
                    auto kind = TmcCore_deadline(seconds,nanos);
                    invalid = ctx.bool_val(kind==2);
                    positive = ctx.bool_val(kind==0);
                } else {
                    positive = (sec > 0 || (sec == 0 && ns != 0)).simplify();
                    invalid = invalid.simplify();
                }
                // Invalid nanoseconds return EINVAL without unlocking the mutex; keep the valid branch if symbolic.
                if (!invalid.is_false() && possible(s.guard && invalid)) {
                    if (!possible(s.guard && !invalid)) {
                        bind(&call,bv(EINVAL,32));
                        return;
                    }
                    need(pending.size()<maxPaths,"path budget");
                    pending.push_back(s);
                    auto &rejected = pending.back();
                    rejected.guard = (s.guard && invalid).simplify();
                    rejected.frames.back().values.insert_or_assign(&call,bv(EINVAL,32));
                    rejected.reschedule = workers.size()>1;
                    s.guard = (s.guard && !invalid).simplify();
                }
                // Clock is post-epoch; a positive deadline allows either wakeup or timeout.
                auto timeout = bv(ETIMEDOUT,32);
                w.timedResult = timeout;
                if (!positive.is_false()) {
                    // Use a distinct symbol per wait in an execution, shared across schedules.
                    auto slot = std::make_pair(id,w.timedCalls++);
                    auto it = wakeInputs.find(slot);
                    if (it == wakeInputs.end())
                        it = wakeInputs.emplace(slot,fresh("wake",1)).first;
                    w.timedResult = z3::ite(positive && it->second!=0,bv(0,32),timeout).simplify();
                }
            }
            auto &lock=locks.at(mutex);
            lock.released=w.clock;
            lock.owner.reset();
            w.relock=mutex;
            frame().pc=&call;
            if (spuriousLimit)
                w.unsignaled=true;
            // Even on timeout, mutex reacquisition goes through the scheduler.
            if (timed && workers.size()==1)
                return;
            // Split between leaving the wait set before signal and waiting to consume a signal.
            // Without a signal, an untimed wait can only leave spuriously; a timed one is settled when it resumes.
            if (!timed && spuriousLimit && w.spuriousWakeups>=*spuriousLimit) {
                spuriousPruned=true;
            } else {
                need(pending.size()<maxPaths,"path budget");
                pending.push_back(s);
                pending.back().reschedule=true;
                if (!timed && spuriousLimit)
                    ++pending.back().threads.workers[id].spuriousWakeups;
            }
            // Even an expired wait can still consume a concurrent signal.
            w.waiting=key;
            return;
        }
        if (name=="pthread_cond_destroy") {
            check(ctx.bool_val(!mask),"destroying awaited condition");
            destroyed[key]=true;
            ok();
            return;
        }
        need(name=="pthread_cond_signal" || name=="pthread_cond_broadcast","unsupported condition operation");
        ok();
        auto choices=wakeChoices(mask,name=="pthread_cond_broadcast");
        auto wake=[](State &state,uint32_t selected) {
            for (unsigned i=0;i<state.threads.workers.size();++i)
                if (selected & (1u<<i)) {
                    state.threads.workers[i].waiting.reset();
                    state.threads.workers[i].unsignaled=false;
                }
        };
        for (size_t i=1;i<choices.size();++i) {
            need(pending.size()<maxPaths,"path budget");
            pending.push_back(s);
            pending.back().reschedule=true;
            wake(pending.back(),choices[i]);
        }
        wake(s,choices.front());
        return;
    }
    check(s.mem.valid(a[0],sizeof(pthread_mutex_t),alignof(pthread_mutex_t),true),"invalid mutex");
    static const pthread_mutex_t initial = PTHREAD_MUTEX_INITIALIZER;
    auto &locks = threads.locks;
    if (name == "pthread_mutex_init") {
        need(a.size()==2 && concrete(a[1])==0,"mutex attributes");
        bool fresh = locks.count(key) ? locks.at(key).destroyed : !initialized(initial,false);
        check(ctx.bool_val(fresh),"mutex already initialized");
        locks[key] = {};
        ok();
        return;
    }
    if (!locks.count(key)) {
        // Accept only standard static initializers.
        need(initialized(initial,true),"mutex initializer");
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
            check(ctx.bool_val(worker.locking!=key && worker.relock!=key),"destroying awaited mutex");
        lock.destroyed=true;
    } else
        throw std::domain_error("unsupported mutex operation");
    ok();
}
