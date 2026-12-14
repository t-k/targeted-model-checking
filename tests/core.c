#include <stdbool.h>
#include <stdint.h>
#ifdef __CPROVER__
void __CPROVER_assert(_Bool, const char *);
#define assert(cond) __CPROVER_assert((cond), #cond)
#else
#include <assert.h>
#endif
#include "generated/TmcCore.h"

// Keep the pre-migration implementation as a reference expression and compare it against extracted functions over all inputs.
void check_private_use(void) {
    uint32_t kind;
    uint8_t flags;
    bool simple=(flags&1)!=0,destination=(flags&2)!=0,exports=(flags&4)!=0;
    bool local=kind==0 || (kind==1 && destination && !exports);
    assert(TmcCore_privateUse(kind,simple,destination,exports)==(simple && local));
}

void check_deadline(void) {
    uint64_t seconds,nanos;
    unsigned decision=TmcCore_deadline(seconds,nanos);
    assert(decision==(nanos>=1000000000 ? 2 : ((int64_t)seconds<0 || (!seconds && !nanos))));
}

void check_acquire(void) {
    uint32_t observed,published;
    bool change=TmcCore_advances(observed,published);
    assert(change==(published>observed));
    assert((change ? published : observed)==(observed>published ? observed : published));
}

void check_order(void) {
    uint32_t n,m;
    bool same;
    bool write,other_write,atomic,other_atomic;
    assert(TmcCore_unordered(same,write,other_write,atomic,other_atomic,n,m)==
           (!same && (write || other_write) && !(atomic && other_atomic) && n>m));
}

void check_midpoint(void) {
    uint32_t n,m;
    if (n<m) {
        uint32_t mid=TmcCore_midpoint(n,m);
        assert(n<=mid && mid<m);
        assert(mid==((uint64_t)n+m)/2);
    }
}

void check_stop(void) {
    uint32_t n,m;
    bool pair,nul;
    assert(TmcCore_stopByte(pair,nul,n,m)==((pair ? n!=m : n==m) || (nul && n==0)));
}

void check_widen(void) {
    uint64_t a,b;
    bool upper;
    bool widen=TmcCore_widens(upper,a,b);
    assert(widen==(upper ? a<b : b<a));
    assert((widen ? b : a)==(upper ? (a>b?a:b) : (a<b?a:b)));
}

void check_arm(void) {
    bool loop,header,back,end,straight,effect;
    uint32_t action=TmcCore_arm(loop,header,back,end,straight,effect);
    assert(action==((loop && !header && !back) ? (end ? 2 : (straight && !effect)) : 0));
}

void check_arm_call(void) {
    uint8_t flags;
    uint64_t arity;
    bool declared=(flags&1)!=0,bundles=(flags&2)!=0;
    bool assertion=(flags&4)!=0,assumption=(flags&8)!=0;
    bool overflow=(flags&16)!=0;
    bool accepted=TmcCore_armCall(declared,bundles,assertion,assumption,overflow,arity);
    assert(accepted==(declared && !bundles && (((assertion || overflow) && arity==2) || (assumption && arity==1))));
}

void check_stack(void) {
    uint64_t mark,current,stamp,top;
    assert(TmcCore_stackMatches(mark,stamp,top)==
           (mark==0 ? stamp==0 : top!=UINT64_MAX && stamp==top+1));
    uint64_t depth=TmcCore_stackDepth(mark,current);
    assert((depth!=UINT64_MAX)==(mark!=0 && mark-1<=current));
    if (depth!=UINT64_MAX) {
        assert(depth<=current);
        assert(depth+1==mark);
    }
}

void check_coefficient(void) {
    uint64_t x,mask;
    uint64_t n=TmcCore_negMagnitude(x,mask);
    assert((n!=0)==(x<=mask && x>mask/2));
    if (n!=0)
        assert(n-1==mask-x);
}

void check_quotient(void) {
    uint8_t flags;
    uint32_t threshold,q;
    bool left=(flags&1)!=0, strict=(flags&2)!=0;
    bool step=TmcCore_quotientStep(left,strict);
    uint64_t lower=(uint64_t)threshold+step;
    bool expected=left ? (strict ? q<threshold : q<=threshold)
                       : (strict ? threshold<q : threshold<=q);
    assert(expected==(left ? lower>q : lower<=q));
}

void check_calls(void) {
    uint64_t a,b,w,p,q;
    uint32_t n,m;
    bool same,store,load;
    assert(TmcCore_combine(a,b,w,p,q)==(a!=0 && a==b && w==1 && p==q));
    assert(TmcCore_later(n,m,p)==(!p && n<m));
    assert(TmcCore_forward(same,n,m,store,load)==(same && n==m && store==load));
}

void check_disjoint(void) {
    uint64_t a,b; uint32_t n,m;
    assert(TmcCore_separate(a,n,b,m)==((unsigned __int128)a+n<=b || (unsigned __int128)b+m<=a));
}

int main(void) {
    check_private_use();
    check_deadline();
    check_acquire();
    check_order();
    check_midpoint();
    check_stop();
    check_widen();
    check_arm();
    check_arm_call();
    check_stack();
    check_coefficient();
    check_quotient();
    check_calls();
    check_disjoint();
}

void check_receipt(void) {
    bool pass,hit,known,commit;
    uint32_t decision=TmcCore_receipt(pass,hit,known,commit);
    assert((decision!=0)==((pass!=hit) && (!hit || known)));
    assert((decision==2)==(pass && !hit && commit));
    assert(decision<=2);
}

void check_pal_publish(void) {
    uint8_t flags;
    bool reused=(flags&1)!=0,verified=(flags&2)!=0,equivalent=(flags&4)!=0;
    uint32_t publication=TmcCore_palPublish(reused,verified,equivalent);
    assert((publication!=0)==(equivalent && (reused!=verified)));
    assert((publication==2)==(equivalent && verified && !reused));
    assert(publication<=2);
}

void check_access(void) {
    uint32_t off,lo,hi,width,align,available;
    uint64_t size;
    bool live,write,readonly;
    uint64_t end=(uint64_t)off+width;
    bool valid=live && !(write && readonly) && (off>=lo) && (end<=hi) && (end<=size)
        && (align<=available) && ((align<=1) || ((off & (align-1))==0));
    assert(TmcCore_access(off,lo,hi,width,size,align,available,live,write,readonly)==valid);
}

void check_interval(void) {
    uint64_t a,b,c,d,x,y;
    bool strict;
    uint32_t answer=TmcCore_interval(a,b,c,d,strict);
    bool always=strict ? b<c : b<=c;
    bool never=strict ? a>=d : a>d;
    assert(answer==(always ? 1 : never ? 2 : 0));
    if (a<=x && x<=b && c<=y && y<=d) {
        bool actual=strict ? x<y : x<=y;
        assert(answer==0 || actual==(answer==1));
    }
}

void check_prefix(void) {
    uint64_t old_size,new_size,index;
    bool share=TmcCore_prefix(old_size,new_size);
    assert(share==(old_size>=new_size));
    uint64_t count=share ? new_size : old_size;
    assert(count<=old_size && count<=new_size);
    assert(count==old_size || count==new_size);
    assert((index<count)==(index<old_size && index<new_size));
}

void check_tail(void) {
    uint32_t available,stride;
    uint32_t length=TmcCore_tail(available,stride);
    assert(length==(stride==0 ? 0 : available-available%stride));
    assert(length<=available);
}

// Compare endpoint calculation against the mathematical result evaluated directly in a wider integer type.
void check_offset(void) {
    uint32_t base,from,to,limit;
    int64_t result=(int64_t)base+to-from;
    uint32_t distance=to<from ? from-to : to-from;
    assert(TmcCore_offsetFits(base,distance,limit,to<from)==
           (base<=limit && result>=0 && result<=limit));
}

void check_product(uint8_t b) {
    uint8_t a;
    uint16_t limit;
    assert(TmcCore_productFits(a,b,limit)==(a*b<=limit));
}

// In mutation testing, compare equivalence against the verified implementation over all 64-bit inputs.
void check_product_equivalence(void) {
    uint64_t a,b,limit;
    assert(TmcCore_productFits(a,b,limit)==(b==0 || a<=limit/b));
}

void check_offset_equivalence(void) {
    uint64_t base,distance,limit;
    bool down;
    assert(TmcCore_offsetFits(base,distance,limit,down)==
           (base<=limit && (down ? distance<=base : distance<=limit-base)));
}

void check_fits_array(void) {
    uint64_t elements; uint32_t extent;
    assert(TmcCore_fitsArray(elements,extent)==
           (extent!=0 && elements<=(uint64_t)INT64_MAX/4/extent));
}

void check_arg_layout(void) {
    bool byval,sret,has_call,call_byval,call_sret;
    uint64_t size,call_size;
    uint32_t r=TmcCore_argLayout(byval,sret,has_call,call_byval,call_sret,size,call_size);
    bool ok_size=size>0 && size<=UINT32_MAX && (!has_call || size==call_size);
    bool match=!has_call || (byval==call_byval && sret==call_sret);
    uint32_t expected=(byval && sret) || !match ? 3u : (!byval && !sret) ? 0u : !ok_size ? 3u : (byval ? 1u : 2u);
    assert(r==expected);
}

void check_odd_inverse(void) {
    uint32_t odd;
    uint32_t x=1u;
    for (int i=0; i<5; ++i)
        x = x * (2u - odd * x);
    assert(TmcCore_oddInverse(odd) == x);
}

void check_aggregate_bounds(void) {
    uint32_t offset,width,limit;
    assert(TmcCore_aggregateBounds(offset,width,limit)==
           (width>0 && (uint64_t)offset+width<=limit));
}

void check_rwlock_action(void) {
    uint32_t op,readers,self_readers;
    bool has_writer,self_writer;
    uint32_t r=TmcCore_rwlockAction(op,has_writer,self_writer,readers,self_readers);
    uint32_t expected=
        op==0 ? (self_writer ? 3u : has_writer ? 1u : 0u) :
        op==1 ? (has_writer ? 2u : 0u) :
        op==2 ? ((self_writer || self_readers>0) ? 3u : (has_writer || readers>0) ? 1u : 0u) :
        op==3 ? ((has_writer || readers>0) ? 2u : 0u) :
        op==4 ? ((self_writer || self_readers>0) ? 0u : 3u) :
        op==5 ? ((has_writer || readers>0) ? 3u : 0u) : 3u;
    assert(r==expected);
}
