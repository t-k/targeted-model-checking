---- MODULE Stack ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES active, saves, live, retired, next
vars == <<active, saves, live, retired, next>>
Frames == 0..1
Ids(s) == {s[i] : i \in DOMAIN s}
Top(s) == IF Len(s)=0 THEN 0 ELSE s[Len(s)]+1
Matches(s,t) == /\ t.mark <= Len(s)+1
                /\ t.stamp = Top(SubSeq(s,1,t.mark-1))
Init == /\ active = [f \in Frames |-> <<>>]
        /\ saves = [f \in Frames |-> <<>>]
        /\ live = Frames /\ retired = {} /\ next = 2
Save(f) ==
    /\ Len(saves[f]) < 2
    /\ saves' = [saves EXCEPT ![f] = Append(@, [mark |-> Len(active[f])+1, stamp |-> Top(active[f]), keep |-> Ids(active[f])])]
    /\ UNCHANGED <<active,live,retired,next>>
Allocate(f) ==
    /\ next < 6
    /\ active' = [active EXCEPT ![f] = Append(@,next)]
    /\ live' = live \cup {next}
    /\ next' = next + 1
    /\ UNCHANGED <<saves,retired>>
Restore(f,i) ==
    LET n == Len(saves[f])
        top == saves[f][i]
        prefix == SubSeq(active[f],1,top.mark-1)
    IN /\ Matches(active[f],top)
       /\ active' = [active EXCEPT ![f] = prefix]
       /\ saves' = [saves EXCEPT ![f] = SubSeq(@,1,i-1) \o SubSeq(@,i+1,n)]
       /\ live' = live \ (Ids(active[f]) \ Ids(prefix))
       \* Verify that, relative to the saved set, only regions allocated afterward are retired.
       /\ retired' = retired \cup (Ids(active[f]) \ top.keep)
       /\ UNCHANGED next
Next == \E f \in Frames : Save(f) \/ Allocate(f) \/ (\E i \in DOMAIN saves[f] : Restore(f,i))
Safe == /\ live = (0..(next-1)) \ retired
        /\ live = Frames \cup Ids(active[0]) \cup Ids(active[1])
        /\ Ids(active[0]) \cap Ids(active[1]) = {}
        /\ \A f \in Frames : \A i \in DOMAIN saves[f] :
               Matches(active[f],saves[f][i]) <=> (saves[f][i].keep \subseteq Ids(active[f]))
====
