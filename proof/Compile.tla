---- MODULE Compile ----
EXTENDS Naturals, FiniteSets
VARIABLES jobs, closed
Units == 1..4
Init == /\ jobs = [i \in Units |-> "running"]
        /\ closed = "open"
Finish(i) == /\ jobs[i] = "running"
             /\ \E status \in {"ok","error"} : jobs' = [jobs EXCEPT ![i] = status]
             /\ UNCHANGED closed
Collect(i) == /\ jobs[i] \in {"ok","error"}
              /\ jobs' = [jobs EXCEPT ![i] = IF @ = "ok" THEN "done" ELSE "failed"]
              /\ UNCHANGED closed
Close == /\ \A i \in Units : jobs[i] \in {"done","failed"}
         /\ closed' = IF "failed" \in {jobs[i] : i \in Units} THEN "abort" ELSE "link"
         /\ UNCHANGED jobs
Next == (\E i \in Units : Finish(i) \/ Collect(i)) \/ Close
Safe == /\ (closed = "link" => \A i \in Units : jobs[i] = "done")
        /\ (closed # "open" => \A i \in Units : jobs[i] \in {"done","failed"})
====
