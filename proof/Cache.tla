---- MODULE Cache ----
EXTENDS Naturals
VARIABLES key, cache, pending, hit
Keys == 1..3
Safe == {1,2}
Init == /\ key = 1 /\ cache = {} /\ pending = {} /\ hit = {}
Next == \/ /\ key' \in Keys /\ UNCHANGED <<cache,pending,hit>>
        \/ /\ key \in Safe /\ pending' = pending \cup {key}
           /\ UNCHANGED <<key,cache,hit>>
        \/ \E k \in pending: /\ cache' = cache \cup {k}
                            /\ pending' = pending \ {k}
                            /\ UNCHANGED <<key,hit>>
        \/ /\ cache' = cache \ {key} /\ UNCHANGED <<key,pending,hit>>
        \/ /\ key \in cache /\ hit' = hit \cup {key}
           /\ UNCHANGED <<key,cache,pending>>
Sound == hit \subseteq Safe
====
