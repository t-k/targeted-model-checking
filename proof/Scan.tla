---- MODULE Scan ----
EXTENDS Naturals
VARIABLES stops, n, i, result
Init == /\ stops \in SUBSET (0..5)
        /\ n \in 0..6
        /\ i = 0 /\ result = n
Next == /\ UNCHANGED <<stops,n>>
        /\ IF i = n \/ result < n THEN UNCHANGED <<i,result>>
           ELSE /\ i' = i + 1
                /\ result' = IF i \in stops THEN i ELSE result
\* A candidate is any stop position or the length; accept it only when no earlier witness exists.
Accepted(k) == /\ k = n \/ (k < n /\ k \in stops)
               /\ \A j \in 0..(k-1) : j \notin stops
Safe == /\ (i = n \/ result < n) => (\A k \in 0..n : Accepted(k) <=> k = result)
        /\ i <= n
        /\ \A j \in 0..(i-1) : j \in stops => j = result
        /\ result < n => (result \in stops /\ i = result + 1)
====
