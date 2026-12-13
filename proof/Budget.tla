---- MODULE Budget ----
EXTENDS Naturals
VARIABLES worker, result, cached, isolated
Init == /\ worker = "start" /\ result = "none" /\ cached = FALSE /\ isolated = FALSE
Next ==
    \/ /\ worker = "start" /\ isolated' = TRUE /\ UNCHANGED <<worker,result,cached>>
    \/ /\ worker = "start" /\ worker' = "run" /\ isolated' = TRUE
       /\ UNCHANGED <<result,cached>>
    \/ /\ worker = "start" /\ worker' = IF isolated THEN "run" ELSE "unknown"
       /\ UNCHANGED <<isolated,result,cached>>
    \/ /\ worker = "run" /\ worker' \in {"pass","fail","unknown"}
       /\ UNCHANGED <<isolated,result,cached>>
    \/ /\ result = "none" /\ result' = "unknown"
       /\ UNCHANGED <<isolated,worker,cached>>
    \/ /\ result = "none" /\ worker \in {"pass","fail","unknown"} /\ result' = worker
       /\ UNCHANGED <<isolated,worker,cached>>
    \/ /\ worker = "pass" /\ cached' = TRUE /\ UNCHANGED <<isolated,worker,result>>
    \/ UNCHANGED <<isolated,worker,result,cached>>
Safe == /\ (cached => worker = "pass")
        /\ (result = "pass" => worker = "pass")
        /\ (worker \in {"run","pass","fail"} => isolated)
====
