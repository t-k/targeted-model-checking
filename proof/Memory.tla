---- MODULE Memory ----
EXTENDS Naturals
VARIABLES live, next, values, invalid, decoded
Ids == 1..3
Init == /\ decoded = {} /\ live = {} /\ next = 1 /\ values = {} /\ invalid = FALSE
Step ==
  \/ /\ next \in Ids /\ live' = live \cup {next}
     /\ next' = next + 1 /\ UNCHANGED <<values,invalid>>
  \/ \E p \in Ids :
       \/ /\ live' = live \ {p} /\ UNCHANGED <<values,invalid,next>>
       \/ \E i \in 0..3 :
           /\ p \in decoded /\ p \in live /\ i + 1 <= 3
           /\ values' = values \cup {<<p,i>>}
           /\ invalid' = invalid \/ p \notin live \/ p >= next \/ i >= 3
           /\ UNCHANGED <<live,next>>
Next == \/ /\ UNCHANGED decoded /\ Step
        \/ /\ \E p \in Ids : decoded' = decoded \cup {p}
           /\ UNCHANGED <<live,next,values,invalid>>
Sound == /\ decoded \subseteq Ids /\ ~invalid /\ \A p \in live : p < next
         /\ \A cell \in values : cell[1] < next /\ cell[2] < 3
====
