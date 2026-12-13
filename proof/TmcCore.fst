module TmcCore

module U = FStar.UInt64
module W = FStar.UInt32

// 関数復帰とループ出口で共有する判定。同期区間を越えた合流を認めない。
let combine (call other workers before after:U.t)
  : Tot (r:bool{r <==> U.v call <> 0 /\ U.v call = U.v other /\ U.v workers = 1 /\ U.v before = U.v after}) =
  not (U.eq call 0UL) && U.eq call other && U.eq workers 1UL && U.eq before after

let later (previous current:W.t) (parked:U.t)
  : Tot (r:bool{r <==> U.v parked = 0 /\ W.v previous < W.v current}) =
  U.eq parked 0UL && W.lt previous current

// ポインタの由来はバイト値だけでは復元できないので表現の種別も照合する。
let forward (same:bool) (written requested:W.t) (stored loaded:bool)
  : Tot (r:bool{r <==> same /\ W.v written = W.v requested /\ stored = loaded}) =
  same && W.eq written requested && stored = loaded

// 端点は数学的整数で仕様化し、実装では順序を確かめた後に差を取る。
let separate (a n b m:U.t)
  : Tot (r:bool{r <==> U.v a + U.v n <= U.v b \/ U.v b + U.v m <= U.v a}) =
  if U.lt a b then U.lte n (U.sub b a)
  else if U.lt b a then U.lte m (U.sub a b)
  else U.eq n 0UL || U.eq m 0UL

// 0は拒否、1は受理、2は受理して新しい証明記録を公開する。
let receipt (pass hit known commit:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r <> 0 <==> ((pass /\ ~hit) \/ (hit /\ ~pass /\ known))) /\
    (W.v r = 2 <==> pass /\ ~hit /\ commit)}) =
  if pass = hit then 0ul
  else if hit then (if known then 1ul else 0ul)
  else if commit then 2ul else 1ul
