---- MODULE Publication ----
EXTENDS Naturals, Sequences
VARIABLES history, reference
Inputs == {0,1}
Locations == {0,1}
Targets == [Inputs -> Locations]
Init == /\ history = <<>>
        /\ reference = [x \in Inputs |-> [p \in Locations |-> 0]]
Write(addr, atomic) ==
    LET k == Len(history) + 1
        old == [i \in 1..Len(history) |->
                [site |-> history[i].site,
                 live |-> {x \in history[i].live : addr[x] # history[i].site[x]}]]
    IN /\ history' = Append(old, [site |-> addr, live |-> IF atomic THEN Inputs ELSE {}])
       /\ reference' = [x \in Inputs |-> [reference[x] EXCEPT ![addr[x]] = IF atomic THEN k ELSE 0]]
Next == IF Len(history) = 4 THEN UNCHANGED <<history,reference>>
        ELSE \E addr \in Targets, atomic \in BOOLEAN : Write(addr,atomic)
\* For each input, the acquire candidate matches the concrete last publisher and is at most one.
Safe == \A x \in Inputs, p \in Locations :
    {i \in 1..Len(history) : x \in history[i].live /\ history[i].site[x] = p}
      = IF reference[x][p] = 0 THEN {} ELSE {reference[x][p]}
====
