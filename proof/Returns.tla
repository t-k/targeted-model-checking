---- MODULE Returns ----
EXTENDS Naturals, FiniteSets
VARIABLES open, parked, done, skipped, valid
All == 1..4
Init == /\ open = All /\ parked = {} /\ done = {} /\ skipped = {}
        /\ valid \in SUBSET All
Visit(i) ==
    /\ i \in open /\ open' = open \ {i}
    /\ IF i \in valid THEN
          \/ /\ parked' = parked \cup {i} /\ UNCHANGED <<done,skipped>>
          \/ /\ done' = done \cup {i} /\ UNCHANGED <<parked,skipped>>
       ELSE /\ skipped' = skipped \cup {i} /\ UNCHANGED <<parked,done>>
\* Even when running subsequent checks immediately, all parked exits are included.
Resume(i) ==
    /\ i \in open \cap valid /\ parked # {}
    /\ open' = open \ {i} /\ parked' = {}
    /\ done' = done \cup parked \cup {i}
    /\ UNCHANGED skipped
Next == /\ UNCHANGED valid
        /\ IF open = {} THEN
              /\ done' = done \cup parked /\ parked' = {} /\ UNCHANGED <<open,skipped>>
           ELSE \E i \in open : Visit(i) \/ Resume(i)
Safe == /\ open \cup parked \cup done \cup skipped = All
        /\ Cardinality(open)+Cardinality(parked)+Cardinality(done)+Cardinality(skipped)=4
        /\ parked \cup done \subseteq valid
        /\ skipped \cap valid = {}
        /\ (open = {} /\ parked = {}) => done = valid
====
