---- MODULE Forward ----
\* Values of recent writes are forwarded to later reads instead of reading memory. Two paths write independently and may join.
EXTENDS Naturals, FiniteSets
CONSTANTS Capacity, Broken
VARIABLES bytes, cache
Paths == {1,2}
Addresses == 0..2
Values == {0,1}
\* A write covers `at` and, for two bytes, `at + 1`.
Writes == {w \in [at : Addresses, n : {1,2}, lo : Values, hi : Values] :
             /\ w.at + w.n <= 3
             /\ (w.n = 1 => w.hi = 0)}
Overlap(a,n,b,m) == a < b + m /\ b < a + n
Without(entries,at,n) ==
  IF Broken = "overlap" THEN {w \in entries : w.at # at}
  ELSE {w \in entries : ~Overlap(at,n,w.at,w.n)}
Init == bytes = [p \in Paths |-> [a \in Addresses |-> 0]] /\ cache = [p \in Paths |-> {}]
Store(p,w) ==
  LET kept == Without(cache[p],w.at,w.n) IN
  /\ bytes' = [bytes EXCEPT ![p] = [a \in Addresses |-> IF a = w.at THEN w.lo
                                     ELSE IF w.n = 2 /\ a = w.at + 1 THEN w.hi ELSE bytes[p][a]]]
  /\ \E room \in SUBSET kept :
       /\ Cardinality(room) < Capacity
       /\ (Cardinality(kept) < Capacity => room = kept)
       /\ cache' = [cache EXCEPT ![p] = room \cup {w}]
\* A write through a symbolic offset may change any byte.
Unknown(p) == \E a \in Addresses, v \in Values :
  /\ bytes' = [bytes EXCEPT ![p][a] = v]
  /\ cache' = [cache EXCEPT ![p] = IF Broken = "unknown" THEN @ ELSE {}]
Same(v,w) == v.at = w.at /\ v.n = w.n
\* Path c is the one that was really taken; both paths then continue from the merged state.
Join(c) ==
  LET shared == {w \in cache[c] : \E v \in cache[3-c] : Same(v,w)} IN
  /\ bytes' = [p \in Paths |-> bytes[c]]
  /\ cache' = [p \in Paths |-> IF Broken = "join" THEN cache[1] ELSE shared]
Next == \/ \E p \in Paths : Unknown(p) \/ (\E w \in Writes : Store(p,w))
        \/ \E c \in Paths : Join(c)
Safe == \A p \in Paths : /\ Cardinality(cache[p]) <= Capacity
                         /\ \A w \in cache[p] : /\ bytes[p][w.at] = w.lo
                                                /\ (w.n = 2 => bytes[p][w.at + 1] = w.hi)
====
