#include <stdbool.h>
#include <stdint.h>
#include <assert.h>
#include "generated/TmcCore.h"

// 移行前の実装を参照式として残し、抽出された関数と全入力で比較する。
int main(void) {
    uint64_t a,b,w,p,q;
    uint32_t n,m;
    bool same,store,load;
    assert(TmcCore_combine(a,b,w,p,q)==(a!=0 && a==b && w==1 && p==q));
    assert(TmcCore_later(n,m,p)==(!p && n<m));
    assert(TmcCore_forward(same,n,m,store,load)==(same && n==m && store==load));
    assert(TmcCore_separate(a,n,b,m)==((unsigned __int128)a+n<=b || (unsigned __int128)b+m<=a));
}

void check_receipt(void) {
    bool pass,hit,known,commit;
    uint32_t decision=TmcCore_receipt(pass,hit,known,commit);
    assert((decision!=0)==((pass!=hit) && (!hit || known)));
    assert((decision==2)==(pass && !hit && commit));
    assert(decision<=2);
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
