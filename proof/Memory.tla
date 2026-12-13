---- MODULE Memory ----
EXTENDS Naturals
VARIABLES live, next, values, invalid
Ids == 1..3
Init == /\ live = {} /\ next = 1 /\ values = {} /\ invalid = FALSE
Next ==
  \/ /\ next \in Ids /\ live' = live \cup {next}
     /\ next' = next + 1 /\ UNCHANGED <<values,invalid>>
  \/ \E p \in Ids :
       \/ /\ live' = live \ {p} /\ UNCHANGED <<values,invalid,next>>
       \/ \E i \in 0..3 :
           /\ p \in live /\ i + 1 <= 3
           /\ values' = values \cup {<<p,i>>}
           /\ invalid' = invalid \/ p >= next \/ i >= 3
           /\ UNCHANGED <<live,next>>
Sound == /\ ~invalid /\ \A p \in live : p < next
         /\ \A cell \in values : cell[1] < next /\ cell[2] < 3
====
