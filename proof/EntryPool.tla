---- MODULE EntryPool ----
\* The parent runs every entry in a worker process of its own, at most `Workers` at a time. A worker sends its result and
\* ends; it may be killed at any moment, also between sending and ending. The parent reports each entry exactly once: with
\* the result it received, or as lost when the worker ended without sending one.
EXTENDS Naturals, FiniteSets
CONSTANTS Items, Workers, NoticeLoss, KeepOthers
VARIABLES next, state, report, twice, verdict
vars == <<next,state,report,twice,verdict>>
All == 1..Items
Live == {i \in All : state[i] \in {"running","sent"}}
Init == /\ next = 1 /\ state = [i \in All |-> "waiting"] /\ report = [i \in All |-> "none"]
        /\ twice = FALSE /\ verdict = "pending"
Tell(i,what) == report' = [report EXCEPT ![i] = what] /\ twice' = (twice \/ report[i] # "none")
Spawn == /\ verdict = "pending" /\ next <= Items /\ Cardinality(Live) < Workers
         /\ state' = [state EXCEPT ![next] = "running"] /\ next' = next + 1 /\ UNCHANGED <<report,twice,verdict>>
Send(i) == /\ state[i] = "running" /\ state' = [state EXCEPT ![i] = "sent"] /\ UNCHANGED <<next,report,twice,verdict>>
End(i) == /\ state[i] = "running" /\ state' = [state EXCEPT ![i] = "killed"] /\ UNCHANGED <<next,report,twice,verdict>>
\* Whatever a worker sent completely stays readable, no matter how the worker ends afterwards.
Receive(i) == /\ verdict = "pending" /\ state[i] = "sent" /\ report[i] = "none" /\ Tell(i,"result")
              /\ state' = [state EXCEPT ![i] = "ended"] /\ UNCHANGED <<next,verdict>>
Reap(i) == /\ verdict = "pending" /\ state[i] = "killed" /\ report[i] = "none" /\ state' = [state EXCEPT ![i] = "gone"]
           /\ IF NoticeLoss THEN Tell(i,"lost") ELSE UNCHANGED <<report,twice>>
           /\ verdict' = (IF KeepOthers THEN verdict ELSE "aborted") /\ UNCHANGED next
Decide == /\ verdict = "pending" /\ next > Items /\ \A i \in All : state[i] \in {"ended","gone"}
          /\ verdict' = (IF \E i \in All : report[i] = "lost" THEN "error" ELSE "complete")
          /\ UNCHANGED <<next,state,report,twice>>
Next == Spawn \/ Decide \/ (\E i \in All : Send(i) \/ End(i) \/ Receive(i) \/ Reap(i))
        \/ (verdict # "pending" /\ UNCHANGED vars)
Safe == /\ ~twice /\ Cardinality(Live) <= Workers
        /\ \A i \in All : report[i] = "result" => state[i] = "ended"
        /\ verdict = "complete" => \A i \in All : report[i] = "result"
        /\ verdict # "pending" => \A i \in All : report[i] = (IF state[i] = "ended" THEN "result" ELSE "lost")
====
