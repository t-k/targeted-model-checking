---- MODULE Tls ----
EXTENDS Naturals
VARIABLES phase, cells, escaped, returned, parent
Init == /\ phase = "start" /\ cells = <<0,0>>
        /\ escaped = FALSE /\ returned = FALSE /\ parent = 0
Spawn == /\ phase = "start" /\ phase' = "running"
         /\ cells' = [cells EXCEPT ![2] = 0]
         /\ escaped' \in BOOLEAN
         /\ UNCHANGED <<parent,returned>>
Write == /\ phase \in {"start","running"}
         /\ cells' = [cells EXCEPT ![1] = 1]
         /\ parent' = 1
         /\ UNCHANGED <<phase,escaped,returned>>
Child == /\ phase = "running"
         /\ cells' = [cells EXCEPT ![2] = 2]
         /\ UNCHANGED <<phase,parent,escaped,returned>>
Indirect == /\ phase = "running" /\ escaped
            /\ cells' = [cells EXCEPT ![1] = 2]
            /\ UNCHANGED <<phase,parent,escaped,returned>>
Exit == /\ phase = "running" /\ phase' = "done"
        /\ cells' = [cells EXCEPT ![2] = 3]
        /\ returned' = TRUE /\ UNCHANGED <<parent,escaped>>
Join == /\ phase = "done" /\ phase' = "joined"
        /\ UNCHANGED <<cells,parent,escaped,returned>>
Next == Spawn \/ Write \/ Child \/ Indirect \/ Exit \/ Join
        \/ (phase = "joined" /\ UNCHANGED <<phase,cells,escaped,returned,parent>>)
Safe == /\ (~escaped => cells[1] = parent)
        /\ (returned <=> cells[2] = 3)
        /\ (phase = "joined" => returned)
        /\ (phase = "running" => cells[2] \in {0,2})
====
