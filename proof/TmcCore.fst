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

// 幅0の位置は領域の末尾を許す。位置と幅の和は64ビットで計算する。
let access (off lo hi width:W.t) (size:U.t) (align available:W.t)
           (live write readonly:bool)
  : Tot (r:bool{r <==>
      live /\ ~(write /\ readonly) /\ W.v lo <= W.v off /\
      W.v off + W.v width <= W.v hi /\ W.v off + W.v width <= U.v size /\
      W.v align <= W.v available /\
      (if W.v align = 0 then True else FStar.UInt.logand #32 (W.v off) (W.v align - 1) = 0)}) =
  let wide = FStar.Int.Cast.uint32_to_uint64 in
  let finish = U.add (wide off) (wide width) in
  let aligned = if W.eq align 0ul then true
                else W.eq (W.logand off (W.sub align 1ul)) 0ul in
  live && not (write && readonly) && W.lte lo off &&
  U.lte finish (wide hi) && U.lte finish size &&
  W.lte align available && aligned

// 左右の区間に含まれる任意の値で比較結果が一定なら1（真）か2（偽）を返す。
// 0では記号比較を残す。符号付きの順序は呼出し側で符号ビットを反転する。
let interval (a b c d:U.t) (strict:bool)
  : Tot (r:W.t{
      W.v r = (if (if strict then U.v b < U.v c else U.v b <= U.v c) then 1
               else if (if strict then U.v a >= U.v d else U.v a > U.v d) then 2 else 0) /\
      (forall (x y:nat). U.v a <= x /\ x <= U.v b /\ U.v c <= y /\ y <= U.v d /\ W.v r <> 0 ==>
        (W.v r = 1 <==> (if strict then x < y else x <= y)))}) =
  if strict then
    (if U.lt b c then 1ul else if U.lte d a then 2ul else 0ul)
  else
    (if U.lte b c then 1ul else if U.lt d a then 2ul else 0ul)

// 再割り当て後の全バイトが従来の範囲内であれば配列の式を共有できる。
let prefix (old_size new_size:U.t)
  : Tot (r:bool{r <==> (forall (i:nat). i < U.v new_size ==> i < U.v old_size)}) =
  U.lte new_size old_size

// 柔軟配列の末尾で要素1個に満たないバイトを除く。
let tail (available stride:W.t)
  : Tot (r:W.t{W.v r <= W.v available /\
      (if W.v stride = 0 then W.v r = 0
       else W.v r = W.v available - W.v available % W.v stride)}) =
  if W.eq stride 0ul then 0ul
  else W.sub available (W.rem available stride)

// 分岐から合流点までの各ブロックを検査する。合流点自身は合流後に一度だけ実行する。
let arm (same_loop header back at_end straight hazard:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r = 1 <==> same_loop /\ ~header /\ ~back /\ ~at_end /\ straight /\ ~hazard) /\
    (W.v r = 2 <==> same_loop /\ ~header /\ ~back /\ at_end)}) =
  if not same_loop || header || back then 0ul
  else if at_end then 2ul
  else if straight && not hazard then 1ul
  else 0ul

// 端点を更新するのは区間が厳密に広がる場合だけ。更新後は両方の値を覆う。
let widens (upper:bool) (prior incoming:U.t)
  : Tot (r:bool{
      (r <==> (if upper then U.v prior < U.v incoming else U.v incoming < U.v prior)) /\
      (let result = if r then U.v incoming else U.v prior in
       if upper then U.v prior <= result /\ U.v incoming <= result
       else result <= U.v prior /\ result <= U.v incoming)}) =
  if upper then U.lt prior incoming else U.lt incoming prior

// 比較では不一致、検索では一致で停止する。文字列は終端でも止まる。
let stopByte (pair nul:bool) (x y:W.t)
  : Tot (r:bool{r <==> (if pair then W.v x <> W.v y else W.v x = W.v y) \/ (nul /\ W.v x = 0)}) =
  let terminator = nul && W.eq x 0ul in
  if pair then terminator || not (W.eq x y) else terminator || W.eq x y

// 証人を含む閉区間を左右どちらへ狭めても長さが減る。
let midpoint (lo:W.t) (hi:W.t{W.v lo < W.v hi})
  : Tot (r:W.t{W.v lo <= W.v r /\ W.v r < W.v hi /\
               W.v r = W.v lo + (W.v hi - W.v lo) / 2}) =
  W.add lo (W.div (W.sub hi lo) 2ul)

// 範囲が重なるか調べる必要があるのは、同期でまだ観測していない別スレッドの操作だけ。
let unordered (same writing other_write atomic other_atomic:bool) (stamp observed:W.t)
  : Tot (r:bool{r <==> ~same /\ (writing \/ other_write) /\ ~(atomic /\ other_atomic) /\
                         W.v observed < W.v stamp}) =
  not same && (writing || other_write) && not (atomic && other_atomic) && W.lt observed stamp

// 成分ごとの最大値が変わる場合に限って、取得の有無で時計が分岐する。
let advances (observed published:W.t)
  : Tot (r:bool{(r <==> W.v observed < W.v published) /\
      (let next = if r then W.v published else W.v observed in
       W.v observed <= next /\ W.v published <= next)}) =
  W.lt observed published

// ホストの符号付き64ビット時刻をビット列で受け取る。2は不正、1はエポック以前、0は正の期限。
let deadline (sec ns:U.t)
  : Tot (r:W.t{W.v r = (if U.v ns >= 1000000000 then 2
      else if U.v sec >= 9223372036854775808 \/ (U.v sec = 0 /\ U.v ns = 0) then 1
      else 0)}) =
  if U.lte 1000000000UL ns then 2ul
  else if U.lte 9223372036854775808UL sec then 1ul
  else if U.eq sec 0UL && U.eq ns 0UL then 1ul
  else 0ul

// 0はロード、1はストア、その他は未分類。アドレス自体を格納するストアは公開に当たる。
let privateUse (kind:W.t) (simple destination exports:bool)
  : Tot (r:bool{r <==> simple /\ (W.v kind = 0 \/ (W.v kind = 1 /\ destination /\ ~exports))}) =
  if W.eq kind 0ul then simple
  else W.eq kind 1ul && simple && destination && not exports

// Cの等価性とPulseの証拠が一つそろった場合に限り公開する。
// 1はCの記録のみ、2は新たに検証したPulseの記録も公開する。
let palPublish (reused verified equivalent:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r <> 0 <==> equivalent /\ (reused <> verified)) /\
    (W.v r = 2 <==> equivalent /\ verified /\ ~reused)}) =
  if equivalent then receipt verified reused true true else 0ul

// 外部宣言された検査、仮定、オーバーフロー付き演算を合流区間内で許可する。
let armCall (declared bundles assertion assumption overflow:bool) (arity:U.t)
  : Tot (r:bool{r <==> declared /\ ~bundles /\
      (((assertion \/ overflow) /\ U.v arity = 2) \/ (assumption /\ U.v arity = 1))}) =
  if not declared || bundles then false
  else if U.eq arity 2UL then assertion || overflow
  else assumption && U.eq arity 1UL

// 位置を距離だけ移動しても両端を越えないことを、折り返しなしで判定する。
let offsetFits (base distance limit:U.t) (down:bool)
  : Tot (r:bool{r <==> U.v base <= U.v limit /\
      (if down then U.v distance <= U.v base else U.v base + U.v distance <= U.v limit)}) =
  if U.lt limit base then false
  else if down then U.lte distance base
  else U.lte distance (U.sub limit base)

// 積の絶対値が上限に収まる条件。除数が0のときは積も0。
let productFits (a b limit:U.t)
  : Tot (r:bool{r <==> U.v a * U.v b <= U.v limit}) =
  if U.eq b 0UL then true
  else (
    FStar.Math.Lemmas.lemma_div_mod (U.v limit) (U.v b);
    U.lte a (U.div limit b))

// 商を右辺に置いた下限検査へ変換する。左辺にあった場合は結果を反転する。
let quotientStep (left strict:bool)
  : Tot (step:bool{forall (x q:nat).
      (if left then (if strict then q < x else q <= x)
       else (if strict then x < q else x <= q)) <==>
      (let lower = if step then x + 1 else x in
       if left then lower > q else lower <= q)}) =
  not (left = strict)

// 法がmask+1のとき、上半分の係数を同じ剰余の負数で表す。0は変換不要を表す。
let negMagnitude (x mask:U.t)
  : Tot (n:U.t{(U.v n <> 0 <==> U.v x <= U.v mask /\ 2 * U.v x > U.v mask) /\
               (U.v n <> 0 ==> U.v x + U.v n == U.v mask + 1)}) =
  if U.lte x mask && U.lt (U.sub mask x) x
  then U.add (U.sub mask x) 1UL
  else 0UL

// 深さに1を加えた保存値を検査し、復元後に残す動的領域の個数を返す。
let stackDepth (mark current:U.t)
  : Tot (d:U.t{(U.v d <> 18446744073709551615 <==>
                  U.v mark > 0 /\ U.v mark <= U.v current + 1) /\
               (U.v d <> 18446744073709551615 ==> U.v d <= U.v current /\ U.v d + 1 == U.v mark)}) =
  if U.lt 0UL mark && U.lte (U.sub mark 1UL) current then U.sub mark 1UL
  else 18446744073709551615UL

// 空の接頭辞は0、それ以外は末尾の割り当て番号に1を加えた値で識別する。
let stackMatches (depth stamp top:U.t)
  : Tot (r:bool{r <==> (if U.v depth = 0 then U.v stamp = 0 else U.v stamp = U.v top + 1)}) =
  if U.eq depth 0UL then U.eq stamp 0UL
  else U.lt 0UL stamp && U.eq (U.sub stamp 1UL) top

// 多次元配列の総要素数と4バイト要素の積がINT64_MAXに収まることを判定する。
let fitsArray (elements:U.t) (extent:W.t)
  : Tot (r:bool{r <==> W.v extent <> 0 /\ U.v elements * W.v extent * 4 <= 9223372036854775807}) =
  if W.eq extent 0ul then false
  else (
    let cap = 2305843009213693951UL in
    let e = FStar.Int.Cast.uint32_to_uint64 extent in
    FStar.Math.Lemmas.lemma_div_mod (U.v cap) (U.v e);
    U.lte elements (U.div cap e))

// 関数引数のbyval・sret属性と呼出し側の一致を判定する。0=通常、1=byval、2=sret、3=不正。
let argLayout (byval sret has_call call_byval call_sret:bool) (size call_size:U.t)
  : Tot (r:W.t{W.v r <= 3 /\
      (W.v r = 0 <==> ~byval /\ ~sret /\ (~has_call \/ (~call_byval /\ ~call_sret))) /\
      (W.v r = 1 <==> byval /\ ~sret /\ (~has_call \/ (call_byval /\ ~call_sret /\ U.v size = U.v call_size)) /\
                      0 < U.v size /\ U.v size <= 4294967295) /\
      (W.v r = 2 <==> ~byval /\ sret /\ (~has_call \/ (~call_byval /\ call_sret /\ U.v size = U.v call_size)) /\
                      0 < U.v size /\ U.v size <= 4294967295)}) =
  if byval && sret then 3ul
  else if has_call && (byval <> call_byval || sret <> call_sret) then 3ul
  else if not byval && not sret then 0ul
  else if U.eq size 0UL || U.gt size 4294967295UL then 3ul
  else if has_call && not (U.eq size call_size) then 3ul
  else if byval then 1ul
  else 2ul

private let lemma_poly (q k:int)
  : Lemma ((q * k + 1) * (2 - (q * k + 1)) == 1 + (-(q * q)) * (k * k)) =
  let open FStar.Math.Lemmas in
  let qk = q * k in
  distributivity_add_left qk 1 (1 - qk);
  distributivity_sub_right qk 1 qk;
  paren_mul_right q k qk;
  paren_mul_left k q k;
  swap_mul k q;
  paren_mul_right q q (k * k);
  distributivity_sub_left 0 (q * q) (k * k)

private let lemma_newton_step (a:pos) (x:nat) (k:pos) (d:pos)
  : Lemma (requires (a * x) % k = 1 % k /\ 4294967296 = (k * k) * d)
          (ensures (let y = (x * ((2 - (a * x) % 4294967296) % 4294967296)) % 4294967296 in
                    (a * y) % (k * k) = 1 % (k * k))) =
  let open FStar.Math.Lemmas in
  let m = 4294967296 in
  let kk = k * k in
  let ax = a * x in
  let r = (2 - ax % m) % m in
  let y = (x * r) % m in
  modulo_modulo_lemma (x * r) kk d;
  lemma_mod_mul_distr_r a y kk;
  lemma_mod_mul_distr_r a (x * r) kk;
  assert ((a * y) % kk = (a * (x * r)) % kk);
  assert (a * (x * r) = ax * r);
  modulo_modulo_lemma (2 - ax % m) kk d;
  lemma_mod_mul_distr_r ax r kk;
  lemma_mod_mul_distr_r ax (2 - ax % m) kk;
  modulo_modulo_lemma ax kk d;
  lemma_mod_sub_distr 2 (ax % m) kk;
  lemma_mod_sub_distr 2 ax kk;
  lemma_mod_mul_distr_r ax (2 - ax) kk;
  assert ((a * y) % kk = (ax * (2 - ax)) % kk);
  if k = 1 then ()
  else (
    lemma_div_mod ax k;
    let q = ax / k in
    assert (ax = q * k + 1);
    lemma_poly q k;
    lemma_mod_plus 1 (-(q * q)) kk
  )

// 32ビット奇数のモジュラ逆元をニュートン法5段（分岐なし）で求める。
let oddInverse (odd:W.t)
  : Tot (r:W.t{W.v odd % 2 = 1 ==> W.v (W.mul_mod odd r) = 1}) =
  let step (x:W.t) : Tot W.t = W.mul_mod x (W.sub_mod 2ul (W.mul_mod odd x)) in
  let x1 = step 1ul in
  let x2 = step x1 in
  let x3 = step x2 in
  let x4 = step x3 in
  let x5 = step x4 in
  if W.v odd % 2 = 1 then (
    let a = W.v odd in
    lemma_newton_step a 1 2 1073741824;
    lemma_newton_step a (W.v x1) 4 268435456;
    lemma_newton_step a (W.v x2) 16 16777216;
    lemma_newton_step a (W.v x3) 256 65536;
    lemma_newton_step a (W.v x4) 65536 1
  );
  x5

// Aggregate値の部分ビット範囲が全体の幅に収まり、幅が正であることを折り返しなしで判定する。
let aggregateBounds (offset width limit:W.t)
  : Tot (r:bool{r <==> W.v width > 0 /\ W.v offset + W.v width <= W.v limit}) =
  let wide = FStar.Int.Cast.uint32_to_uint64 in
  W.gt width 0ul && U.lte (U.add (wide offset) (wide width)) (wide limit)

// rwlockの操作(0=rdlock,1=tryrdlock,2=wrlock,3=trywrlock,4=unlock,5=destroy)の結果を判定する。
// 0=即成功、1=待機、2=EBUSY、3=違反。
let rwlockAction (op:W.t) (has_writer self_writer:bool) (readers self_readers:W.t)
  : Tot (r:W.t{W.v r <= 3 /\
      (W.v op = 0 ==> (W.v r = (if self_writer then 3 else if has_writer then 1 else 0))) /\
      (W.v op = 1 ==> (W.v r = (if has_writer then 2 else 0))) /\
      (W.v op = 2 ==> (W.v r = (if self_writer || W.v self_readers > 0 then 3
                                else if has_writer || W.v readers > 0 then 1 else 0))) /\
      (W.v op = 3 ==> (W.v r = (if has_writer || W.v readers > 0 then 2 else 0))) /\
      (W.v op = 4 ==> (W.v r = (if self_writer || W.v self_readers > 0 then 0 else 3))) /\
      (W.v op = 5 ==> (W.v r = (if has_writer || W.v readers > 0 then 3 else 0))) /\
      (W.v op > 5 ==> W.v r = 3)}) =
  if W.eq op 0ul then (if self_writer then 3ul else if has_writer then 1ul else 0ul)
  else if W.eq op 1ul then (if has_writer then 2ul else 0ul)
  else if W.eq op 2ul then (
    if self_writer || W.gt self_readers 0ul then 3ul
    else if has_writer || W.gt readers 0ul then 1ul
    else 0ul)
  else if W.eq op 3ul then (if has_writer || W.gt readers 0ul then 2ul else 0ul)
  else if W.eq op 4ul then (if self_writer || W.gt self_readers 0ul then 0ul else 3ul)
  else if W.eq op 5ul then (if has_writer || W.gt readers 0ul then 3ul else 0ul)
  else 3ul
