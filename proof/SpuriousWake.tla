---- MODULE SpuriousWake ----
\* --max-spurious-wakeups bounds only wakeups without a signal. `Retry` distinguishes `while` from `if` around the wait.
EXTENDS Naturals
CONSTANTS Limit, Retry, PruneSignaled
VARIABLES pc, owner, ready, signaler, count
vars == <<pc,owner,ready,signaler,count>>
Init == pc = "enter" /\ owner = "none" /\ ready = FALSE /\ signaler = "start" /\ count = 0
Enter == /\ pc = "enter" /\ owner = "none"
         /\ owner' = "waiter" /\ pc' = "check" /\ UNCHANGED <<ready,signaler,count>>
Check == /\ pc = "check"
         /\ pc' = IF ready THEN "after" ELSE "waiting"
         /\ owner' = IF ready THEN owner ELSE "none"
         /\ UNCHANGED <<ready,signaler,count>>
Spurious == /\ pc = "waiting" /\ count < Limit
            /\ pc' = "relock" /\ count' = count + 1 /\ UNCHANGED <<owner,ready,signaler>>
Resume == /\ pc = "relock" /\ owner = "none"
          /\ owner' = "waiter" /\ pc' = (IF Retry THEN "check" ELSE "after")
          /\ UNCHANGED <<ready,signaler,count>>
Leave == /\ pc = "after" /\ pc' = "done" /\ owner' = "none" /\ UNCHANGED <<ready,signaler,count>>
Lock == /\ signaler = "start" /\ owner = "none"
        /\ owner' = "signaler" /\ signaler' = "locked" /\ UNCHANGED <<pc,ready,count>>
Signal == /\ signaler = "locked" /\ signaler' = "signaled" /\ ready' = TRUE
          /\ pc' = IF pc = "waiting" /\ (~PruneSignaled \/ count < Limit) THEN "relock" ELSE pc
          /\ UNCHANGED <<owner,count>>
Unlock == /\ signaler = "signaled" /\ signaler' = "done" /\ owner' = "none" /\ UNCHANGED <<pc,ready,count>>
Finished == pc = "done" /\ signaler = "done" /\ UNCHANGED vars
Next == Enter \/ Check \/ Spurious \/ Resume \/ Leave \/ Lock \/ Signal \/ Unlock \/ Finished
Safe == /\ (pc = "after" => ready)
        /\ count <= Limit
        /\ (pc = "check" => owner = "waiter")
====
