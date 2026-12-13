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
\* 3ビットで両辺を移動し、逆元による候補と最初の一致を照合する。
Factor(d) == IF d % 2 = 1 THEN 1 ELSE IF d % 4 = 2 THEN 2 ELSE 4
Trips(d,g) == LET f == Factor(d)
              IN ((g \div f) * (d \div f)) % (8 \div f)
Stride == \A a,b,g \in 0..7 :
            LET d == (a+8-b)%8
                hits == {k \in 0..7 : (k*a)%8 = (g+k*b)%8}
                n == Trips(d,g)
            IN d # 0 => IF g % Factor(d) = 0
                         THEN n \in hits /\ (\A k \in hits : n <= k)
                         ELSE hits = {}
ASSUME Stride
====
