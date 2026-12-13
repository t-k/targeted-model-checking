---- MODULE Condition ----
EXTENDS Naturals, FiniteSets
VARIABLES owner, waiting, relock, done, notified, all
W == {1,2}
Init == /\ owner = 0 /\ waiting = {} /\ relock = {} /\ done = {}
        /\ notified = FALSE /\ all \in BOOLEAN
Enter(i) == /\ owner = 0 /\ i \notin waiting \cup relock \cup done
            /\ owner' = i /\ UNCHANGED <<waiting,relock,done,notified>>
Wait(i) == /\ owner = i /\ ~notified /\ owner' = 0
           /\ waiting' = waiting \cup {i} /\ UNCHANGED <<relock,done,notified>>
Wake(S) == /\ waiting' = waiting \ S /\ relock' = relock \cup S
           /\ UNCHANGED <<owner,done>>
Spurious(i) == /\ i \in waiting /\ Wake({i}) /\ UNCHANGED notified
Notify == /\ owner = 0 /\ ~notified /\ notified' = TRUE
          /\ IF all \/ waiting = {} THEN Wake(waiting)
             ELSE \E i \in waiting : Wake({i})
Resume(i) == /\ i \in relock /\ owner = 0 /\ owner' = i
             /\ relock' = relock \ {i} /\ UNCHANGED <<waiting,done,notified>>
Exit(i) == /\ owner = i /\ notified /\ owner' = 0
           /\ done' = done \cup {i} /\ UNCHANGED <<waiting,relock,notified>>
Next == /\ UNCHANGED all
        /\ (Notify \/ (\E i \in W : Enter(i) \/ Wait(i) \/ Spurious(i) \/ Resume(i) \/ Exit(i))
             \/ (done = W /\ UNCHANGED <<owner,waiting,relock,done,notified>>))
Safe == /\ owner \notin waiting \cup relock \cup done
        /\ waiting \cap relock = {} /\ done \cap (waiting \cup relock) = {}
        /\ (notified /\ all => waiting = {})
        /\ (notified => Cardinality(waiting) <= 1)
        /\ (done # {} => notified)
====
