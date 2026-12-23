---- MODULE StateTable ----
\* Exploration that skips registered states. A full table stops registering but keeps comparing, so nothing is lost.
\* A skipped path has not completed: whether any did decides if the result is vacuous.
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Capacity, SkipWhenFull, CountSkipped, Feasible
VARIABLES work, seen, visited, completed
Nodes == 0..6
\* Two diamonds in a row followed by a tail, so that paths meet repeatedly.
Successors(n) == CASE n = 0 -> <<1,2>> [] n = 1 -> <<3>> [] n = 2 -> <<3>> [] n = 3 -> <<4,5>>
                   [] n = 4 -> <<6>> [] n = 5 -> <<6>> [] OTHER -> <<>>
Init == work = <<0>> /\ seen = {} /\ visited = {} /\ completed = FALSE
Full == Cardinality(seen) >= Capacity
Step == /\ work # <<>>
        /\ LET n == Head(work) IN
           IF n \in seen \/ (SkipWhenFull /\ Full)
           THEN /\ work' = Tail(work) /\ UNCHANGED <<seen,visited>>
                /\ completed' = (completed \/ CountSkipped)
           ELSE /\ visited' = visited \cup {n}
                /\ seen' = IF Full THEN seen ELSE seen \cup {n}
                /\ work' = Successors(n) \o Tail(work)
                /\ completed' = (completed \/ (Successors(n) = <<>> /\ Feasible))
Next == Step \/ (work = <<>> /\ UNCHANGED <<work,seen,visited,completed>>)
Safe == /\ Cardinality(seen) <= Capacity
        /\ seen \subseteq visited
        /\ (work = <<>> => visited = Nodes)
        /\ (work = <<>> => (completed <=> Feasible))
====
