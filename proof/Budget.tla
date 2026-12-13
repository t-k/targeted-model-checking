---- MODULE Budget ----
EXTENDS Naturals
VARIABLES worker, result, cached
Init == /\ worker = "run" /\ result = "none" /\ cached = FALSE
Next ==
    \/ /\ worker = "run" /\ worker' \in {"pass","fail","unknown"}
       /\ UNCHANGED <<result,cached>>
    \/ /\ result = "none" /\ result' = "unknown"
       /\ UNCHANGED <<worker,cached>>
    \/ /\ result = "none" /\ worker # "run" /\ result' = worker
       /\ UNCHANGED <<worker,cached>>
    \/ /\ worker = "pass" /\ cached' = TRUE /\ UNCHANGED <<worker,result>>
    \/ UNCHANGED <<worker,result,cached>>
Safe == /\ (cached => worker = "pass")
        /\ (result = "pass" => worker = "pass")
====
