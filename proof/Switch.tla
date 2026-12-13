---- MODULE Switch ----
EXTENDS Naturals, FiniteSets
VARIABLES labels, seen, selected, resumed
Inputs == 0..4
Arms == 1..3
\* 末尾の入力はdefault。異なる入力から同じ腕へ進んでもよい。
Init == /\ labels \in [Inputs -> Arms]
        /\ labels[4] = 3
        /\ seen = {} /\ selected = [x \in Inputs |-> 0]
        /\ resumed = FALSE
Visit(a) ==
    /\ a \in Arms \ seen
    /\ seen' = seen \cup {a}
    /\ selected' = [x \in Inputs |-> IF labels[x] = a THEN a ELSE selected[x]]
    /\ UNCHANGED <<labels,resumed>>
Next == IF seen = Arms
        THEN /\ resumed' = TRUE /\ UNCHANGED <<labels,seen,selected>>
        ELSE \E a \in Arms : Visit(a)
Safe == /\ \A x \in Inputs : selected[x] = (IF labels[x] \in seen THEN labels[x] ELSE 0)
        /\ resumed => (seen = Arms /\ selected = labels)
====
