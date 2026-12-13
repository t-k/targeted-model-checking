---- MODULE RwLock ----
EXTENDS Naturals

CONSTANTS Workers
VARIABLES writer, readers, destroyed, version, seen

Init ==
    /\ writer = 0
    /\ readers = [w \in Workers |-> 0]
    /\ destroyed = FALSE
    /\ version = 0
    /\ seen = [w \in Workers |-> 0]

TotalReaders ==
    LET Sum[S \in SUBSET Workers] ==
        IF S = {} THEN 0
        ELSE LET w == CHOOSE x \in S : TRUE
             IN readers[w] + Sum[S \ {w}]
    IN Sum[Workers]

RdLock(w) ==
    /\ ~destroyed
    /\ writer = 0
    /\ readers[w] < 2
    /\ readers' = [readers EXCEPT ![w] = @ + 1]
    /\ seen' = [seen EXCEPT ![w] = version]
    /\ UNCHANGED <<writer, destroyed, version>>

WrLock(w) ==
    /\ ~destroyed
    /\ writer = 0
    /\ TotalReaders = 0
    /\ writer' = w
    /\ seen' = [seen EXCEPT ![w] = version]
    /\ UNCHANGED <<readers, destroyed, version>>

WriteStep(w) ==
    /\ ~destroyed
    /\ writer = w
    /\ version < 2
    /\ version' = version + 1
    /\ seen' = [seen EXCEPT ![w] = version + 1]
    /\ UNCHANGED <<writer, readers, destroyed>>

Unlock(w) ==
    /\ ~destroyed
    /\ \/ (/\ writer = w
           /\ writer' = 0
           /\ UNCHANGED readers)
       \/ (/\ readers[w] > 0
           /\ readers' = [readers EXCEPT ![w] = @ - 1]
           /\ UNCHANGED writer)
    /\ UNCHANGED <<destroyed, version, seen>>

Destroy ==
    /\ ~destroyed
    /\ writer = 0
    /\ TotalReaders = 0
    /\ destroyed' = TRUE
    /\ UNCHANGED <<writer, readers, version, seen>>

Next ==
    \/ (\E w \in Workers : RdLock(w) \/ WrLock(w) \/ WriteStep(w) \/ Unlock(w))
    \/ Destroy
    \/ (destroyed /\ UNCHANGED <<writer, readers, destroyed, version, seen>>)

MutualExclusion ==
    writer /= 0 => TotalReaders = 0

DestroySafe ==
    destroyed => (writer = 0 /\ TotalReaders = 0)

VisibilitySafe ==
    \A w \in Workers : (writer = w \/ readers[w] > 0) => seen[w] = version

Spec == Init /\ [][Next]_<<writer, readers, destroyed, version, seen>>
====
