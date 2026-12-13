---- MODULE Batch ----
EXTENDS Naturals
VARIABLES compiled, checked, published, failed, valid
Inputs == 1..2
Entries == 1..3
Init == /\ compiled = {} /\ checked = {} /\ published = {}
        /\ failed = FALSE /\ valid \in SUBSET Entries
Translate == /\ compiled # Inputs
             /\ \E i \in Inputs \ compiled : compiled' = compiled \cup {i}
             /\ UNCHANGED <<checked, published, failed>>
Check == /\ compiled = Inputs
         /\ \E i \in Entries \ checked :
              /\ checked' = checked \cup {i}
              /\ failed' = (i \notin valid)
         /\ UNCHANGED <<compiled,published>>
Publish == /\ checked = Entries
           /\ \E i \in Entries \ published : published' = published \cup {i}
           /\ UNCHANGED <<compiled, checked, failed>>
Abort == /\ published = {} /\ failed' = TRUE
         /\ UNCHANGED <<compiled, checked, published>>
Next == /\ UNCHANGED valid
        /\ IF failed \/ published = Entries THEN UNCHANGED <<compiled, checked, published, failed>>
           ELSE Translate \/ Check \/ Publish \/ Abort
Safe == published # {} => (compiled = Inputs /\ checked = Entries /\ valid = Entries /\ ~failed)
====
