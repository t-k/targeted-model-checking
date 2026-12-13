---- MODULE Impact ----
EXTENDS Naturals
VARIABLES state, pending, cache, result
States == [choice : 0..1, a : 0..1, b : 0..1, bound : 0..1]
Value(s) == IF s.choice = 0 THEN s.a ELSE s.b
Key(s) == <<s.choice, Value(s), s.bound>>
Pass(s) == Value(s) = 0 /\ s.bound = 1
Init == /\ state \in States /\ pending = {} /\ cache = {} /\ result = {}
Next == \/ /\ state' \in States
           /\ UNCHANGED <<pending, cache, result>>
        \/ /\ Pass(state)
           /\ pending' = pending \cup {Key(state)}
           /\ UNCHANGED <<state, cache, result>>
        \/ \E key \in pending:
             /\ pending' = pending \ {key}
             /\ cache' = cache \cup {key}
             /\ UNCHANGED <<state, result>>
        \/ /\ cache' = cache \ {Key(state)}
           /\ UNCHANGED <<state, pending, result>>
        \/ /\ Key(state) \in cache /\ result' = {state}
           /\ UNCHANGED <<state, pending, cache>>
Sound == \A s \in result : Pass(s)
====
