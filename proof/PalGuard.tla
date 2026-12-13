---- MODULE PalGuard ----
EXTENDS Naturals
VARIABLES limit, proof, checked, published, caller, verified
Init == /\ limit = 2 /\ proof = {} /\ checked = {} /\ published = {}
        /\ caller \in 1..3 /\ verified = {}
Prove == /\ proof' = proof \cup {limit}
         /\ UNCHANGED <<limit,checked,published,caller,verified>>
Compare == /\ limit \in proof /\ checked' = checked \cup {limit}
           /\ UNCHANGED <<limit,proof,published,caller,verified>>
Publish == /\ limit \in checked /\ published' = published \cup {limit}
           /\ UNCHANGED <<limit,proof,checked,caller,verified>>
Call == /\ limit \in published /\ caller <= limit
        /\ verified' = verified \cup {<<limit,caller>>}
        /\ UNCHANGED <<limit,proof,checked,published,caller>>
Edit == /\ limit' \in 1..2 /\ caller' \in 1..3
        /\ UNCHANGED <<proof,checked,published,verified>>
Next == Prove \/ Compare \/ Publish \/ Call \/ Edit
Safe == /\ published \subseteq checked /\ checked \subseteq proof
        /\ (<<limit,caller>> \in verified => limit \in published /\ caller <= limit)
====
