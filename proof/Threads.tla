---- MODULE Threads ----
EXTENDS Naturals, FiniteSets
VARIABLES mode, stage, value, saved, owner, joined, visited
Workers == {1,2}
Init == /\ mode \in {"add","split","mutex"}
        /\ stage = [w \in Workers |-> 0]
        /\ value = 0
        /\ saved = [w \in Workers |-> 0]
        /\ owner = 0 /\ joined = {} /\ visited = {}
Add(w) == /\ mode = "add" /\ stage[w] = 0
          /\ value' = value + 1 /\ stage' = [stage EXCEPT ![w] = 2]
          /\ UNCHANGED <<saved,owner,joined>>
Read(w) == /\ mode # "add" /\ stage[w] = 0 /\ owner = 0
           /\ saved' = [saved EXCEPT ![w] = value]
           /\ stage' = [stage EXCEPT ![w] = 1]
           /\ owner' = IF mode = "mutex" THEN w ELSE 0
           /\ UNCHANGED <<value,joined>>
Write(w) == /\ stage[w] = 1 /\ (mode # "mutex" \/ owner = w)
            /\ value' = saved[w] + 1 /\ stage' = [stage EXCEPT ![w] = 2]
            /\ owner' = 0 /\ UNCHANGED <<saved,joined>>
Join(w) == /\ stage[w] = 2 /\ w \notin joined
           /\ joined' = joined \cup {w}
           /\ UNCHANGED <<value,saved,owner,stage>>
Step == \E w \in Workers : Add(w) \/ Read(w) \/ Write(w) \/ Join(w)
Next == /\ UNCHANGED mode
        /\ IF joined = Workers THEN UNCHANGED <<stage,value,saved,owner,joined>> ELSE Step
        /\ visited' = visited \cup {value'}
Safe == /\ (joined = Workers => IF mode = "split" THEN value \in {1,2} ELSE value = 2)
        /\ (owner # 0 => mode = "mutex" /\ stage[owner] = 1)
        /\ (mode = "mutex" => Cardinality({w \in Workers : stage[w] = 1}) <= 1)
        /\ \A w \in joined : stage[w] = 2
NoLostUpdate == joined # Workers \/ value = 2
====
