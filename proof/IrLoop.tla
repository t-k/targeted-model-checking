---- MODULE IrLoop ----
EXTENDS Naturals
VARIABLES start, last, delta, bad, phase, value
Actual(i) == (start + 2*i) % 8
Candidate(i) == (start + delta*i) % 8
Inductive == \A i \in 0..last : i < last => (Candidate(i)+2)%8 = Candidate(i+1)
Init == /\ start \in 0..7 /\ last \in 0..5 /\ delta \in 1..3 /\ bad \in 0..5
        /\ phase = "sample" /\ value = start
Next == /\ UNCHANGED <<start,last,delta,bad>>
        /\ CASE phase = "sample" -> /\ phase' = "prove" /\ value' = Actual(2)
             [] phase = "prove" -> /\ phase' = IF Inductive THEN "check" ELSE "fallback"
                                   /\ value' = start
             [] phase = "check" -> /\ phase' = IF bad < last THEN "fail" ELSE "done"
                                   /\ value' = Candidate(IF bad < last THEN bad ELSE last)
             [] OTHER -> UNCHANGED <<phase,value>>
Safe == /\ (phase = "fallback" => value = start)
        /\ (phase = "fail" => bad < last /\ value = Actual(bad))
        /\ (phase = "done" => bad >= last /\ value = Actual(last))
====
