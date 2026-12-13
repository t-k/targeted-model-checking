module TmcCore

module U = FStar.UInt64
module W = FStar.UInt32

// Predicate shared by function returns and loop exits; forbids merging across synchronization regions.
let combine (call other workers before after:U.t)
  : Tot (r:bool{r <==> U.v call <> 0 /\ U.v call = U.v other /\ U.v workers = 1 /\ U.v before = U.v after}) =
  not (U.eq call 0UL) && U.eq call other && U.eq workers 1UL && U.eq before after

let later (previous current:W.t) (parked:U.t)
  : Tot (r:bool{r <==> U.v parked = 0 /\ W.v previous < W.v current}) =
  U.eq parked 0UL && W.lt previous current

// Pointer provenance cannot be recovered from byte values alone, so also match the representation kind.
let forward (same:bool) (written requested:W.t) (stored loaded:bool)
  : Tot (r:bool{r <==> same /\ W.v written = W.v requested /\ stored = loaded}) =
  same && W.eq written requested && stored = loaded

// Specify endpoints in mathematical integers; the implementation checks ordering before subtracting.
let separate (a n b m:U.t)
  : Tot (r:bool{r <==> U.v a + U.v n <= U.v b \/ U.v b + U.v m <= U.v a}) =
  if U.lt a b then U.lte n (U.sub b a)
  else if U.lt b a then U.lte m (U.sub a b)
  else U.eq n 0UL || U.eq m 0UL

// 0 rejects, 1 accepts, and 2 accepts while publishing a new proof receipt.
let receipt (pass hit known commit:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r <> 0 <==> ((pass /\ ~hit) \/ (hit /\ ~pass /\ known))) /\
    (W.v r = 2 <==> pass /\ ~hit /\ commit)}) =
  if pass = hit then 0ul
  else if hit then (if known then 1ul else 0ul)
  else if commit then 2ul else 1ul

// A zero-width position may reach the end of the region; compute offset + width in 64 bits.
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

// Return 1 (true) or 2 (false) if the comparison outcome is constant across all values in both intervals.
// 0 retains a symbolic comparison; the caller flips the sign bit for signed ordering.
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

// Array expressions can be shared if all reallocated bytes stay within the prior bounds.
let prefix (old_size new_size:U.t)
  : Tot (r:bool{r <==> (forall (i:nat). i < U.v new_size ==> i < U.v old_size)}) =
  U.lte new_size old_size

// Exclude trailing bytes shorter than one element at the end of a flexible array.
let tail (available stride:W.t)
  : Tot (r:W.t{W.v r <= W.v available /\
      (if W.v stride = 0 then W.v r = 0
       else W.v r = W.v available - W.v available % W.v stride)}) =
  if W.eq stride 0ul then 0ul
  else W.sub available (W.rem available stride)

// Check each block from branch to join point; the join point itself runs once after merging.
let arm (same_loop header back at_end straight hazard:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r = 1 <==> same_loop /\ ~header /\ ~back /\ ~at_end /\ straight /\ ~hazard) /\
    (W.v r = 2 <==> same_loop /\ ~header /\ ~back /\ at_end)}) =
  if not same_loop || header || back then 0ul
  else if at_end then 2ul
  else if straight && not hazard then 1ul
  else 0ul

// Update the endpoint only when the interval strictly widens; the result covers both values.
let widens (upper:bool) (prior incoming:U.t)
  : Tot (r:bool{
      (r <==> (if upper then U.v prior < U.v incoming else U.v incoming < U.v prior)) /\
      (let result = if r then U.v incoming else U.v prior in
       if upper then U.v prior <= result /\ U.v incoming <= result
       else result <= U.v prior /\ result <= U.v incoming)}) =
  if upper then U.lt prior incoming else U.lt incoming prior

// Comparison stops on mismatch and search stops on match; strings also stop at the NUL terminator.
let stopByte (pair nul:bool) (x y:W.t)
  : Tot (r:bool{r <==> (if pair then W.v x <> W.v y else W.v x = W.v y) \/ (nul /\ W.v x = 0)}) =
  let terminator = nul && W.eq x 0ul in
  if pair then terminator || not (W.eq x y) else terminator || W.eq x y

// Narrowing a closed interval containing a witness on either side decreases its length.
let midpoint (lo:W.t) (hi:W.t{W.v lo < W.v hi})
  : Tot (r:W.t{W.v lo <= W.v r /\ W.v r < W.v hi /\
               W.v r = W.v lo + (W.v hi - W.v lo) / 2}) =
  W.add lo (W.div (W.sub hi lo) 2ul)

// Overlap checks are needed only for operations in other threads not yet observed via synchronization.
let unordered (same writing other_write atomic other_atomic:bool) (stamp observed:W.t)
  : Tot (r:bool{r <==> ~same /\ (writing \/ other_write) /\ ~(atomic /\ other_atomic) /\
                         W.v observed < W.v stamp}) =
  not same && (writing || other_write) && not (atomic && other_atomic) && W.lt observed stamp

// Branch on acquire only when the per-component maximum changes.
let advances (observed published:W.t)
  : Tot (r:bool{(r <==> W.v observed < W.v published) /\
      (let next = if r then W.v published else W.v observed in
       W.v observed <= next /\ W.v published <= next)}) =
  W.lt observed published

// Receive the host signed 64-bit time as bit patterns: 2 = invalid, 1 = at or before epoch, 0 = positive deadline.
let deadline (sec ns:U.t)
  : Tot (r:W.t{W.v r = (if U.v ns >= 1000000000 then 2
      else if U.v sec >= 9223372036854775808 \/ (U.v sec = 0 /\ U.v ns = 0) then 1
      else 0)}) =
  if U.lte 1000000000UL ns then 2ul
  else if U.lte 9223372036854775808UL sec then 1ul
  else if U.eq sec 0UL && U.eq ns 0UL then 1ul
  else 0ul

// 0 = load, 1 = store, other = unclassified; a store writing the address itself counts as publication.
let privateUse (kind:W.t) (simple destination exports:bool)
  : Tot (r:bool{r <==> simple /\ (W.v kind = 0 \/ (W.v kind = 1 /\ destination /\ ~exports))}) =
  if W.eq kind 0ul then simple
  else W.eq kind 1ul && simple && destination && not exports

// Publish only when C equivalence and a single Pulse proof obligation are paired.
// 1 publishes only the C receipt; 2 also publishes a newly verified Pulse receipt.
let palPublish (reused verified equivalent:bool)
  : Tot (r:W.t{W.v r <= 2 /\
    (W.v r <> 0 <==> equivalent /\ (reused <> verified)) /\
    (W.v r = 2 <==> equivalent /\ verified /\ ~reused)}) =
  if equivalent then receipt verified reused true true else 0ul

// Permit externally declared checks, assumptions, and overflow-checked operations within merged arms.
let armCall (declared bundles assertion assumption overflow:bool) (arity:U.t)
  : Tot (r:bool{r <==> declared /\ ~bundles /\
      (((assertion \/ overflow) /\ U.v arity = 2) \/ (assumption /\ U.v arity = 1))}) =
  if not declared || bundles then false
  else if U.eq arity 2UL then assertion || overflow
  else assumption && U.eq arity 1UL

// Check without wrap-around that shifting a position by distance stays within both bounds.
let offsetFits (base distance limit:U.t) (down:bool)
  : Tot (r:bool{r <==> U.v base <= U.v limit /\
      (if down then U.v distance <= U.v base else U.v base + U.v distance <= U.v limit)}) =
  if U.lt limit base then false
  else if down then U.lte distance base
  else U.lte distance (U.sub limit base)

// Condition that the product fits within limit; when the divisor is 0, the product is 0.
let productFits (a b limit:U.t)
  : Tot (r:bool{r <==> U.v a * U.v b <= U.v limit}) =
  if U.eq b 0UL then true
  else (
    FStar.Math.Lemmas.lemma_div_mod (U.v limit) (U.v b);
    U.lte a (U.div limit b))

// Convert to a lower-bound check with the quotient on the right; flip the result if it was on the left.
let quotientStep (left strict:bool)
  : Tot (step:bool{forall (x q:nat).
      (if left then (if strict then q < x else q <= x)
       else (if strict then x < q else x <= q)) <==>
      (let lower = if step then x + 1 else x in
       if left then lower > q else lower <= q)}) =
  not (left = strict)

// When the modulus is mask+1, represent upper-half coefficients as congruent negative magnitudes; 0 means no conversion needed.
let negMagnitude (x mask:U.t)
  : Tot (n:U.t{(U.v n <> 0 <==> U.v x <= U.v mask /\ 2 * U.v x > U.v mask) /\
               (U.v n <> 0 ==> U.v x + U.v n == U.v mask + 1)}) =
  if U.lte x mask && U.lt (U.sub mask x) x
  then U.add (U.sub mask x) 1UL
  else 0UL

// Validate a saved depth-plus-1 mark and return the number of dynamic regions kept after restore.
let stackDepth (mark current:U.t)
  : Tot (d:U.t{(U.v d <> 18446744073709551615 <==>
                  U.v mark > 0 /\ U.v mark <= U.v current + 1) /\
               (U.v d <> 18446744073709551615 ==> U.v d <= U.v current /\ U.v d + 1 == U.v mark)}) =
  if U.lt 0UL mark && U.lte (U.sub mark 1UL) current then U.sub mark 1UL
  else 18446744073709551615UL

// An empty prefix is identified by 0; otherwise by the trailing allocation ID plus 1.
let stackMatches (depth stamp top:U.t)
  : Tot (r:bool{r <==> (if U.v depth = 0 then U.v stamp = 0 else U.v stamp = U.v top + 1)}) =
  if U.eq depth 0UL then U.eq stamp 0UL
  else U.lt 0UL stamp && U.eq (U.sub stamp 1UL) top

// Check that the product of total multidimensional array elements and 4-byte element size fits in INT64_MAX.
let fitsArray (elements:U.t) (extent:W.t)
  : Tot (r:bool{r <==> W.v extent <> 0 /\ U.v elements * W.v extent * 4 <= 9223372036854775807}) =
  if W.eq extent 0ul then false
  else (
    let cap = 2305843009213693951UL in
    let e = FStar.Int.Cast.uint32_to_uint64 extent in
    FStar.Math.Lemmas.lemma_div_mod (U.v cap) (U.v e);
    U.lte elements (U.div cap e))

// Check agreement of byval/sret attributes between callee and call site: 0=normal, 1=byval, 2=sret, 3=invalid.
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

// Compute the modular inverse of a 32-bit odd integer using 5 branchless Newton iterations.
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

// Check without wrap-around that an aggregate sub-bit-range has positive width and fits within the total width.
let aggregateBounds (offset width limit:W.t)
  : Tot (r:bool{r <==> W.v width > 0 /\ W.v offset + W.v width <= W.v limit}) =
  let wide = FStar.Int.Cast.uint32_to_uint64 in
  W.gt width 0ul && U.lte (U.add (wide offset) (wide width)) (wide limit)

// Determine the outcome of an rwlock operation (0=rdlock, 1=tryrdlock, 2=wrlock, 3=trywrlock, 4=unlock, 5=destroy).
// 0=immediate success, 1=wait, 2=EBUSY, 3=violation.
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
