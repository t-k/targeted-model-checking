---- MODULE WeakMo ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Addrs, Vals, FixEnabled

VARIABLES mem, moHistory, moTainted, moSymWritten, lastOutcome

vars == <<mem, moHistory, moTainted, moSymWritten, lastOutcome>>

Init ==
    /\ mem = [a \in Addrs |-> 0]
    /\ moHistory = [a \in Addrs |-> <<>>]
    /\ moTainted = [a \in Addrs |-> FALSE]
    /\ moSymWritten = FALSE
    /\ lastOutcome = "ok"

AtomicWriteConcrete(a, v) ==
    /\ Len(moHistory[a]) < 3
    /\ mem' = [mem EXCEPT ![a] = v]
    /\ moHistory' = [moHistory EXCEPT ![a] =
            IF Len(@) = 0 THEN <<mem[a], v>> ELSE Append(@, v)]
    /\ UNCHANGED <<moTainted, moSymWritten, lastOutcome>>

\* Non-atomic write (e.g., atomic_init / memset after join) overwriting concrete address a.
NonAtomicWrite(a, v) ==
    /\ mem' = [mem EXCEPT ![a] = v]
    /\ IF FixEnabled THEN
           /\ moHistory' = [moHistory EXCEPT ![a] = <<>>]
           /\ UNCHANGED <<moTainted, moSymWritten, lastOutcome>>
       ELSE
           /\ UNCHANGED <<moHistory, moTainted, moSymWritten, lastOutcome>>

\* Overlapping atomic write with a different width at concrete address a.
MixedWidthAtomicWrite(a, v) ==
    /\ mem' = [mem EXCEPT ![a] = v]
    /\ IF FixEnabled THEN
           /\ moHistory' = [moHistory EXCEPT ![a] = <<>>]
           /\ moTainted' = [moTainted EXCEPT ![a] = TRUE]
           /\ UNCHANGED <<moSymWritten, lastOutcome>>
       ELSE
           /\ UNCHANGED <<moHistory, moTainted, moSymWritten, lastOutcome>>

\* Symbolic-address atomic write whose concrete target happens to be a.
SymbolicAtomicWrite(a, v) ==
    /\ mem' = [mem EXCEPT ![a] = v]
    /\ IF FixEnabled THEN
           /\ moTainted' = [moTainted EXCEPT ![a] = TRUE]
           /\ moSymWritten' = TRUE
           /\ UNCHANGED <<moHistory, lastOutcome>>
       ELSE
           /\ UNCHANGED <<moHistory, moTainted, moSymWritten, lastOutcome>>

Readable(a) ==
    IF Len(moHistory[a]) > 0 THEN
        { moHistory[a][i] : i \in 1..Len(moHistory[a]) }
    ELSE
        { mem[a] }

IsUnknown(a) ==
    moTainted[a] \/ moSymWritten

WeakLoad(a) ==
    /\ lastOutcome' =
           IF IsUnknown(a) THEN "unknown"
           ELSE IF mem[a] \in Readable(a) THEN "ok"
           ELSE "false_pass"
    /\ UNCHANGED <<mem, moHistory, moTainted, moSymWritten>>

Next ==
    \/ \E a \in Addrs, v \in Vals : AtomicWriteConcrete(a, v)
    \/ \E a \in Addrs, v \in Vals : NonAtomicWrite(a, v)
    \/ \E a \in Addrs, v \in Vals : MixedWidthAtomicWrite(a, v)
    \/ \E a \in Addrs, v \in Vals : SymbolicAtomicWrite(a, v)
    \/ \E a \in Addrs : WeakLoad(a)

Spec == Init /\ [][Next]_vars

\* Soundness invariant: weak load never misses the latest memory value without returning UNKNOWN.
Soundness ==
    /\ lastOutcome /= "false_pass"
    /\ \A a \in Addrs : (~IsUnknown(a)) => (mem[a] \in Readable(a))

====
