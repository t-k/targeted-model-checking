---- MODULE Linear ----
EXTENDS Naturals
VARIABLES attempts, saved, checked, failures, expected
vars == <<attempts, saved, checked, failures, expected>>
Init == /\ attempts = 0 /\ saved = 0 /\ checked = 0 /\ failures = 0 /\ expected = 0
Query(bad, result) ==
    LET attempt == attempts - saved < 4
        prune == attempt /\ result = "unsat"
    IN /\ checked < 7
       /\ result = "unsat" => ~bad
       /\ attempts' = attempts + IF attempt THEN 1 ELSE 0
       /\ saved' = saved + IF prune THEN 1 ELSE 0
       /\ checked' = checked + 1
       /\ failures' = failures + IF ~prune /\ bad THEN 1 ELSE 0
       /\ expected' = expected + IF bad THEN 1 ELSE 0
Next == (\E bad \in BOOLEAN, r \in {"sat", "unsat", "unknown"} : Query(bad,r))
        \/ (checked = 7 /\ UNCHANGED vars)
Safe == /\ saved <= attempts /\ attempts <= checked /\ attempts - saved <= 4
        /\ failures = expected
====
