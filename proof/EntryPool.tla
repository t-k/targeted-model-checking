---- MODULE EntryPool ----
\* Worker processes take entries from a shared counter and send results to the parent, which decides once all have ended.
EXTENDS Naturals, FiniteSets
CONSTANTS Items, CheckExit
VARIABLES next, busy, ended, got, twice, verdict
Workers == {1,2}
vars == <<next,busy,ended,got,twice,verdict>>
Init == /\ next = 1 /\ busy = [w \in Workers |-> 0] /\ ended = [w \in Workers |-> "running"]
        /\ got = {} /\ twice = FALSE /\ verdict = "pending"
Take(w) == /\ ended[w] = "running" /\ busy[w] = 0 /\ next <= Items
           /\ busy' = [busy EXCEPT ![w] = next] /\ next' = next + 1 /\ UNCHANGED <<ended,got,twice,verdict>>
Send(w) == /\ ended[w] = "running" /\ busy[w] # 0
           /\ twice' = (twice \/ busy[w] \in got) /\ got' = got \cup {busy[w]}
           /\ busy' = [busy EXCEPT ![w] = 0] /\ UNCHANGED <<next,ended,verdict>>
Finish(w) == /\ ended[w] = "running" /\ busy[w] = 0 /\ next > Items
             /\ ended' = [ended EXCEPT ![w] = "clean"] /\ UNCHANGED <<next,busy,got,twice,verdict>>
Crash(w) == /\ ended[w] = "running"
            /\ ended' = [ended EXCEPT ![w] = "crashed"] /\ UNCHANGED <<next,busy,got,twice,verdict>>
Decide == /\ verdict = "pending" /\ \A w \in Workers : ended[w] # "running"
          /\ verdict' = IF CheckExit /\ \E w \in Workers : ended[w] = "crashed" THEN "error" ELSE "complete"
          /\ UNCHANGED <<next,busy,ended,got,twice>>
Next == (\E w \in Workers : Take(w) \/ Send(w) \/ Finish(w) \/ Crash(w)) \/ Decide
        \/ (verdict # "pending" /\ UNCHANGED vars)
Safe == /\ ~twice
        /\ (verdict = "complete" => got = 1..Items)
====
