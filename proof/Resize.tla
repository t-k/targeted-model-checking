---- MODULE Resize ----
EXTENDS Naturals
VARIABLES size, current, live, bytes, kept
Slots == 1..3
Init == /\ current = 1 /\ live = {1} /\ size = 3 /\ kept = Slots
        /\ bytes = [i \in Slots |-> 1]
\* Values record the generation that produced the byte; shrinking can share the old array directly.
Success(n) ==
    /\ current < 4
    /\ current' = current + 1 /\ live' = (live \ {current}) \cup {current'}
    /\ size' = n /\ kept' = kept \cap (1..n)
    /\ bytes' = IF n <= size THEN bytes
                 ELSE [i \in Slots |-> IF i <= size THEN bytes[i] ELSE current']
Release == /\ live' = live \ {current} /\ size' = 0 /\ kept' = {}
           /\ UNCHANGED <<current,bytes>>
Next == \/ /\ current \in live
           /\ \E n \in 0..3, freeOnFailure \in BOOLEAN :
                \/ Success(n)
                \/ /\ (n = 0 \/ freeOnFailure) /\ Release
        \/ UNCHANGED <<size,current,live,bytes,kept>>
Safe == /\ live \subseteq {current}
        /\ (live = {} => size = 0)
        /\ kept = {i \in 1..size : bytes[i] = 1}
        /\ \A i \in 1..size : bytes[i] \in 1..current
====
