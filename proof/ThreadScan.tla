---- MODULE ThreadScan ----
EXTENDS Naturals
VARIABLES n, stop, offset, sync, seen, race
Ops == {"scan","write"}
Init == /\ n \in 0..5 /\ stop \in 0..5 /\ offset \in 0..5
        /\ sync \in BOOLEAN /\ seen = {} /\ race = FALSE
Count == IF stop < n THEN stop+1 ELSE n
Step(op) == /\ op \in Ops \ seen
            /\ seen' = seen \cup {op}
            /\ race' = (seen # {} /\ ~sync /\ Count > 0 /\ offset < Count)
Next == /\ UNCHANGED <<n,stop,offset,sync>>
        /\ IF seen = Ops THEN UNCHANGED <<seen,race>> ELSE \E op \in Ops : Step(op)
Safe == race = (seen = Ops /\ ~sync /\ offset < n /\ offset <= stop)
====
