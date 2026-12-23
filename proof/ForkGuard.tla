---- MODULE ForkGuard ----
\* A process with a watchdog thread forks workers. The watcher is suspended around fork(), and each side resumes its own
\* under the original deadline. A watched process ends at the deadline, and a worker also ends once its parent is gone.
EXTENDS Naturals
CONSTANTS Deadline, SuspendFirst, RestartClock
VARIABLES now, state, limit, threadsAtFork
Workers == {1,2}
All == {0} \cup Workers
vars == <<now,state,limit,threadsAtFork>>
Threads(p) == IF state[p] = "watched" THEN 2 ELSE 1
Init == /\ now = 0 /\ threadsAtFork = 1
        /\ state = [p \in All |-> IF p = 0 THEN "watched" ELSE "none"] /\ limit = [p \in All |-> Deadline]
Suspend == /\ SuspendFirst /\ state[0] = "watched" /\ \E w \in Workers : state[w] = "none"
           /\ state' = [state EXCEPT ![0] = "bare"] /\ UNCHANGED <<now,limit,threadsAtFork>>
Fork(w) == /\ state[w] = "none" /\ \A v \in Workers : v < w => state[v] # "none"
           /\ state[0] = IF SuspendFirst THEN "bare" ELSE "watched"
           /\ threadsAtFork' = IF Threads(0) > threadsAtFork THEN Threads(0) ELSE threadsAtFork
           /\ state' = [state EXCEPT ![w] = "bare"] /\ UNCHANGED <<now,limit>>
Resume == /\ state[0] = "bare" /\ \A w \in Workers : state[w] # "none"
          /\ state' = [state EXCEPT ![0] = "watched"] /\ UNCHANGED <<now,limit,threadsAtFork>>
Adopt(w) == /\ state[w] = "bare"
            /\ state' = [state EXCEPT ![w] = "watched"]
            /\ limit' = [limit EXCEPT ![w] = IF RestartClock THEN now + Deadline ELSE Deadline]
            /\ UNCHANGED <<now,threadsAtFork>>
Kill == state[0] # "ended" /\ state' = [state EXCEPT ![0] = "ended"] /\ UNCHANGED <<now,limit,threadsAtFork>>
Due(p) == state[p] = "watched" /\ (now >= limit[p] \/ (p # 0 /\ state[0] = "ended"))
Expire(p) == Due(p) /\ state' = [state EXCEPT ![p] = "ended"] /\ UNCHANGED <<now,limit,threadsAtFork>>
\* Watchers and the few instructions between fork() and resuming are fast compared to a tick.
Tick == /\ now < 2 * Deadline /\ \A p \in All : ~Due(p) /\ state[p] # "bare"
        /\ now' = now + 1 /\ UNCHANGED <<state,limit,threadsAtFork>>
Next == \/ Suspend \/ Resume \/ Kill \/ Tick \/ (\E w \in Workers : Fork(w) \/ Adopt(w)) \/ (\E p \in All : Expire(p))
        \/ UNCHANGED vars
Safe == /\ threadsAtFork = 1
        /\ (now > Deadline => \A p \in All : state[p] \in {"none","ended"})
        \* A worker keeps the deadline itself, rather than relying on its parent to end first.
        /\ \A w \in Workers : state[w] = "watched" => limit[w] <= Deadline
====
