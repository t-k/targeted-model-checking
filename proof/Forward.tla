---- MODULE Forward ----
EXTENDS Naturals
VARIABLES bytes, last, value
Addresses == {0,1}
Values == {0,1}
Init == /\ bytes = [a \in Addresses |-> 0] /\ last = 2 /\ value = 0
Store(a,v) == /\ bytes' = [bytes EXCEPT ![a] = v]
              /\ last' = a /\ value' = v
Invalidate == /\ bytes' \in [Addresses -> Values]
              /\ last' = 2 /\ UNCHANGED value
Next == Invalidate \/ (\E a \in Addresses,v \in Values : Store(a,v))
Safe == \A a \in Addresses : (IF last = a THEN value ELSE bytes[a]) = bytes[a]
====
