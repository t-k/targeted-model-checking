---- MODULE Loop ----
EXTENDS Naturals
VARIABLES initial, first, second, k, value, delta, tri
Mod == 4
Init == /\ initial \in 0..(Mod-1) /\ first \in 0..(Mod-1) /\ second \in 0..(Mod-1)
        /\ k = 0 /\ value = initial /\ delta = first /\ tri = 0
Next == /\ UNCHANGED <<initial,first,second>>
        /\ IF k < Mod-1 THEN
             /\ k' = k+1 /\ value' = (value+delta) % Mod
             /\ delta' = (delta+second) % Mod /\ tri' = (tri+k) % Mod
           ELSE UNCHANGED <<k,value,delta,tri>>
Safe == /\ value = (initial + k*first + tri*second) % Mod
        /\ delta = (first + k*second) % Mod
        /\ tri = ((k*k-k) % (2*Mod)) \div 2
====
