---- MODULE DirectSwitch ----
EXTENDS Naturals, FiniteSets
VARIABLES target, stops, pc, falling, exited, live, done
Arms == 1..4
Inputs == 0..4
\* Input 0 has no label; the remaining inputs start executing from their respective positions.
Init == /\ target \in [Inputs -> 0..4]
        /\ target[0] = 0
        /\ stops \in SUBSET Arms
        /\ pc = 1 /\ falling = {} /\ exited = {x \in Inputs : target[x] = 0}
        /\ live = [x \in Inputs |-> 0] /\ done = live
Step ==
    LET direct == {x \in Inputs : target[x] = pc}
        active == falling \cup direct
        value == [x \in Inputs |-> (IF x \in direct THEN 0 ELSE live[x]) + 1]
        stop == pc \in stops \/ pc = 4
    IN /\ pc' = pc+1
       /\ falling' = IF stop THEN {} ELSE active
       /\ exited' = IF stop THEN exited \cup active ELSE exited
       /\ done' = [x \in Inputs |-> IF stop /\ x \in active THEN value[x] ELSE done[x]]
       /\ live' = value
       /\ UNCHANGED <<target,stops>>
Next == IF pc <= 4 THEN Step ELSE UNCHANGED <<target,stops,pc,falling,exited,live,done>>
\* Count the arms traversed before the first break when executing a single input sequentially.
Count(x) == Cardinality({a \in Arms : target[x] > 0 /\ target[x] <= a /\ stops \cap (target[x]..(a-1)) = {}})
Safe == /\ falling \cap exited = {}
        /\ \A x \in falling : live[x] = pc-target[x]
        /\ \A x \in exited : done[x] = Count(x)
        /\ pc=5 => exited=Inputs
====
