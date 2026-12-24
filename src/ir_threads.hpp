#pragma once
#include "ir_race.hpp"
#include "ir_cond.hpp"
#include <llvm/IR/IntrinsicInst.h>
#include <map>
#include <optional>
#include <set>
#include <unordered_set>
#include <vector>

namespace ir {
class Visibility {
    std::unordered_set<const llvm::Value *> privateTls;

    static bool localUse(const llvm::Value *address, const llvm::User *user) {
        if (auto *load = llvm::dyn_cast<llvm::LoadInst>(user))
            return TmcCore_privateUse(0,load->isSimple(),false,false);
        if (auto *store = llvm::dyn_cast<llvm::StoreInst>(user))
            return TmcCore_privateUse(1,store->isSimple(),store->getPointerOperand()==address,
                                      store->getValueOperand()==address);
        return false;
    }

  public:
    // Inspect every use, including the possibility that the same TLS address escapes via another function.
    void inspectTls(const llvm::GlobalVariable &g) {
        std::vector<const llvm::Value *> addresses;
        for (auto *user : g.users()) {
            auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(user);
            if (!call || call->getIntrinsicID()!=llvm::Intrinsic::threadlocal_address)
                return;
            addresses.push_back(call);
        }
        // GEPs stay within the base region; verify all derived addresses before registering them together.
        for (size_t i=0; i<addresses.size(); ++i) {
            auto *address = addresses[i];
            for (auto *use : address->users()) {
                if (auto *gep = llvm::dyn_cast<llvm::GetElementPtrInst>(use)) {
                    if (gep->getPointerOperand()!=address)
                        return;
                    addresses.push_back(gep);
                } else if (!localUse(address,use))
                    return;
            }
        }
        privateTls.insert(addresses.begin(),addresses.end());
    }

    // If a stack slot's address never escapes, accesses to it need not create scheduling splits.
    bool privateSlot(const llvm::Value *address) const {
        using namespace llvm;
        if (!isa<AllocaInst>(address))
            return !privateTls.empty() && privateTls.count(address);
        for (auto *user : address->users()) {
            if (localUse(address,user))
                continue;
            if (auto *call = dyn_cast<IntrinsicInst>(user)) {
                if (call->getIntrinsicID() == Intrinsic::lifetime_start ||
                    call->getIntrinsicID() == Intrinsic::lifetime_end)
                    continue;
            }
            if (auto *call = dyn_cast<CallBase>(user)) {
                if (auto *callee = call->getCalledFunction()) {
                    auto nm = callee->getName();
                    if (nm == "__tmc.freeze" || nm == "\01__tmc.freeze" ||
                        nm == "__tmc.volatile" || nm == "\01__tmc.volatile")
                        continue;
                }
            }
            return false;
        }
        return true;
    }

    bool sharedEvent(const llvm::Instruction *inst) const {
        using namespace llvm;
        if (auto *load = dyn_cast<LoadInst>(inst))
            return !privateSlot(load->getPointerOperand());
        if (auto *store = dyn_cast<StoreInst>(inst))
            return !privateSlot(store->getPointerOperand());
        if (auto *call = dyn_cast<CallInst>(inst)) {
            if (call->getIntrinsicID() == Intrinsic::threadlocal_address)
                return false;
            auto *f = call->getCalledFunction();
            if (!f || !f->isDeclaration())
                return false;
            if (f->getIntrinsicID() == Intrinsic::lifetime_start || f->getIntrinsicID() == Intrinsic::lifetime_end)
                return !privateSlot(call->getArgOperand(call->arg_size()-1));
            return true;
        }
        return isa<AtomicRMWInst,AtomicCmpXchgInst,FenceInst,ReturnInst,VAArgInst>(inst);
    }
};

template<class Frame> struct Threads {
    struct Worker {
        std::vector<Frame> paused;
        std::vector<z3::expr> tls;
        std::optional<z3::expr> result;
        std::optional<unsigned> joining;
        std::optional<uint64_t> locking;
        std::optional<uint64_t> rwRdLocking, rwWrLocking, onceWaiting;
        std::optional<uint64_t> waiting, relock;
        std::optional<z3::expr> timedResult;
        unsigned timedCalls = 0;
        // Tracked only while --max-spurious-wakeups is in effect.
        unsigned spuriousWakeups = 0;
        bool unsignaled = false; // The current wait has not consumed a signal.
        bool joined = false;
        Clock clock;
        std::optional<Clock> releaseFence, pendingAcquire;
    };
    struct Lock {
        std::optional<unsigned> owner;
        bool destroyed = false;
        Clock released;
    };
    struct RwLock {
        std::optional<unsigned> writer;
        std::map<unsigned, unsigned> readers;
        bool destroyed = false;
        Clock writeReleased, readReleased;
        uint32_t totalReaders() const {
            uint32_t sum = 0;
            for (auto &[_, c] : readers)
                sum += c;
            return sum;
        }
        uint32_t selfReaders(unsigned id) const {
            auto it = readers.find(id);
            return it == readers.end() ? 0u : it->second;
        }
    };
    struct Once {
        unsigned state = 0; // 0=unstarted, 1=running, 2=done
        std::optional<unsigned> owner;
        Clock doneClock;
    };
    std::vector<Worker> workers{1};
    std::map<uint64_t,Lock> locks;
    std::map<uint64_t,RwLock> rwlocks;
    std::map<uint64_t,Once> onces;
    std::map<uint64_t,bool> destroyedConditions;
    Races races;
    struct Range {
        z3::expr start, end;
        unsigned worker, stamp;
        bool write, atomic;
    };
    struct Release {
        z3::expr start, end, live;
        Clock clock;
    };
    struct AtomicEntry {
        z3::expr value;
        bool pointer = false;
        unsigned width = 0, writer = 0, stamp = 0;
        bool hasRelease = false;
        Clock releaseClock;
    };
    std::map<std::pair<uint64_t, uint64_t>, std::vector<AtomicEntry>> moHistory;
    std::set<std::pair<uint64_t, uint64_t>> moTainted;
    std::vector<std::pair<z3::expr, z3::expr>> moSymbolicAtomics;
    std::vector<Range> ranges;
    std::vector<Release> releases;
    std::optional<unsigned> atomicOwner;
    Clock closed;
    unsigned active = 0;
    std::vector<unsigned> trace;
    // Forget accesses that every other thread able to act has already observed: observed timestamps never decrease and a
    // new thread starts with those of its creator, so no later access can race with them.
    void forgetObserved() {
        auto settled = [&](unsigned worker, unsigned stamp) {
            for (unsigned i = 0; i < workers.size(); ++i)
                if (i != worker && !workers[i].result && workers[i].clock.stamps[worker] < stamp)
                    return false;
            return true;
        };
        for (auto it = races.history.begin(); it != races.history.end();)
            it = settled(std::get<2>(it->first), it->second) ? races.history.erase(it) : std::next(it);
        ranges.erase(std::remove_if(ranges.begin(), ranges.end(),
                                    [&](const Range &r) { return settled(r.worker, r.stamp); }), ranges.end());
    }
    bool ready(unsigned id) const {
        auto &w = workers.at(id);
        return (!w.waiting || w.timedResult) && (!w.relock || !locks.at(*w.relock).owner) &&
               (!atomicOwner || atomicOwner==id) && !w.result && (!w.joining || workers.at(*w.joining).result) &&
               (!w.locking || !locks.at(*w.locking).owner) &&
               (!w.rwRdLocking || !rwlocks.at(*w.rwRdLocking).writer) &&
               (!w.rwWrLocking || (!rwlocks.at(*w.rwWrLocking).writer && !rwlocks.at(*w.rwWrLocking).totalReaders())) &&
               (!w.onceWaiting || onces.at(*w.onceWaiting).state != 1);
    }
    void select(unsigned id, std::vector<Frame> &frames) {
        if (id != active) {
            workers[active].paused.swap(frames);
            active = id;
            workers[active].paused.swap(frames);
        }
        workers[id].joining.reset();
        workers[id].locking.reset();
        workers[id].rwRdLocking.reset();
        workers[id].rwWrLocking.reset();
        workers[id].onceWaiting.reset();
        trace.push_back(id);
    }
};
} // namespace ir
