---- MODULE Array ----
EXTENDS Naturals
VARIABLES k, seed, stride, reverse, data
Slots == 0..6
Index(j) == IF reverse THEN 6-j*stride ELSE j*stride
Inv(p) == (IF reverse THEN 6-p ELSE p) \div stride
Init == /\ k = 0 /\ seed \in 0..3 /\ stride \in {1,2} /\ reverse \in BOOLEAN
        /\ data = [p \in Slots |-> 0]
Next == /\ UNCHANGED <<seed,stride,reverse>>
        /\ IF k < 4 THEN
             /\ k' = k+1
             /\ data' = [data EXCEPT ![Index(k)] = IF k = 0 THEN seed ELSE (data[Index(k-1)]+1)%4]
           ELSE UNCHANGED <<k,data>>
Safe == \A p \in Slots : data[p] = IF Inv(p)<k /\ Index(Inv(p))=p THEN (seed+Inv(p))%4 ELSE 0
====
