---- MODULE ArmCall ----
EXTENDS Naturals
VARIABLES allowed, valid, seen, live, failed

Inputs == 0..5
Arms == 0..2
Branch(a) == {x \in Inputs : x % 3 = a}
Covered == {x \in Inputs : x % 3 \in seen}

Init == /\ allowed \in SUBSET Inputs
        /\ valid \in SUBSET Inputs
        /\ seen = {} /\ live = {} /\ failed = {}

\* Assertions before an assumption check all inputs; assertions after it check only the narrowed inputs.
Visit(a) ==
    /\ a \in Arms \ seen
    /\ seen' = seen \cup {a}
    /\ live' = live \cup (Branch(a) \cap allowed)
    /\ failed' = failed \cup ((IF a = 0 THEN Branch(a) ELSE Branch(a) \cap allowed) \ valid)
    /\ UNCHANGED <<allowed,valid>>
Next == (\E a \in Arms : Visit(a)) \/ (seen = Arms /\ UNCHANGED <<allowed,valid,seen,live,failed>>)
Safe == /\ live = (Covered \cap allowed)
        /\ failed = {x \in Covered : x \notin valid /\ (x % 3 = 0 \/ x \in allowed)}
        /\ seen = Arms => live = allowed
====
