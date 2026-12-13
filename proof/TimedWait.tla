---- MODULE TimedWait ----
EXTENDS Naturals
VARIABLES kind, phase, owner, destroyed, status
Init == /\ kind \in {"invalid","past","positive"}
        /\ phase = "enter" /\ owner = "caller"
        /\ destroyed = FALSE /\ status = "pending"
Enter == /\ phase = "enter" /\ UNCHANGED destroyed
         /\ IF kind = "invalid"
            THEN /\ phase' = "done" /\ status' = "invalid" /\ UNCHANGED owner
            ELSE /\ owner' = "free" /\ UNCHANGED status
                 /\ phase' \in {"waiting","relock"}
Worker == /\ phase \in {"waiting","relock"}
          /\ owner = "free" /\ owner' = "other"
          /\ UNCHANGED <<status,phase,destroyed>>
Notify == /\ owner = "other" /\ phase = "waiting"
          /\ phase' = "relock" /\ UNCHANGED <<status,owner,destroyed>>
Destroy == /\ owner = "other" /\ phase = "relock"
           /\ destroyed' = TRUE /\ UNCHANGED <<status,owner,phase>>
Unlock == /\ owner = "other" /\ owner' = "free"
          /\ UNCHANGED <<status,phase,destroyed>>
Resume == /\ owner = "free" /\ phase \in {"waiting","relock"}
          /\ phase' = "done" /\ owner' = "caller"
          /\ status' \in IF kind = "past"
                         THEN {"timeout"} ELSE {"timeout","success"}
          /\ UNCHANGED destroyed
Next == /\ UNCHANGED kind
        /\ (Enter \/ Worker \/ Notify \/ Destroy \/ Unlock \/ Resume
            \/ (phase = "done" /\ UNCHANGED <<phase,owner,destroyed,status>>))
Safe == /\ (phase = "done" => owner = "caller")
        /\ (kind = "invalid" => owner = "caller" /\ ~destroyed)
        /\ (phase = "waiting" => kind # "invalid" /\ ~destroyed)
        /\ (status = "success" => kind = "positive")
        /\ (status = "invalid" => kind = "invalid")
        /\ (phase = "done" <=> status # "pending")
====
