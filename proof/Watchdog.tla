---- MODULE Watchdog ----
EXTENDS Naturals

\* Two-phase group shutdown (SIGTERM -> 50ms -> SIGKILL) with guardian ignoring SIGTERM
\* so that even if supervisor is SIGKILLed mid-shutdown, guardian finishes stopping the group.
VARIABLES sup, wrk, grd, hlp, ext, deadline, hlpTimeout, stderrFull, published

vars == <<sup, wrk, grd, hlp, ext, deadline, hlpTimeout, stderrFull, published>>

Init ==
    /\ sup = "running"
    /\ wrk = "init"
    /\ grd = "idle"
    /\ hlp = "idle"
    /\ ext = "idle"
    /\ deadline = FALSE
    /\ hlpTimeout = FALSE
    /\ stderrFull \in BOOLEAN
    /\ published = FALSE

StartWorker ==
    /\ sup = "running"
    /\ wrk = "init"
    /\ wrk' = "running"
    /\ grd' = "waiting"
    /\ UNCHANGED <<sup, hlp, ext, deadline, hlpTimeout, stderrFull, published>>

StartHelper ==
    /\ wrk = "running"
    /\ hlp = "idle"
    /\ hlp' = "running"
    /\ UNCHANGED <<sup, wrk, grd, ext, deadline, hlpTimeout, stderrFull, published>>

StartExtChild ==
    /\ wrk = "running"
    /\ ext = "idle"
    /\ ext' = "running"
    /\ UNCHANGED <<sup, wrk, grd, hlp, deadline, hlpTimeout, stderrFull, published>>

HelperPass ==
    /\ hlp = "running"
    /\ hlp' = "exited_ok"
    /\ UNCHANGED <<sup, wrk, grd, ext, deadline, hlpTimeout, stderrFull, published>>

HelperFail ==
    /\ hlp = "running"
    /\ hlp' = "exited_err"
    /\ UNCHANGED <<sup, wrk, grd, ext, deadline, hlpTimeout, stderrFull, published>>

ExtChildExit ==
    /\ ext = "running"
    /\ ext' = "exited"
    /\ UNCHANGED <<sup, wrk, grd, hlp, deadline, hlpTimeout, stderrFull, published>>

Publish ==
    /\ wrk = "running"
    /\ hlp = "exited_ok"
    /\ ~published
    /\ published' = TRUE
    /\ UNCHANGED <<sup, wrk, grd, hlp, ext, deadline, hlpTimeout, stderrFull>>

\* Worker exits normally leaving guardian alive until supervisor's SupReapNormal kills the group
\* (or GuardianFire cleans up if supervisor was SIGKILLed).
WorkerExitNormal ==
    /\ wrk = "running"
    /\ hlp \in {"idle", "exited_ok", "exited_err", "stopped"}
    /\ wrk' = "exited"
    /\ UNCHANGED <<sup, grd, hlp, ext, deadline, hlpTimeout, stderrFull, published>>

WorkerCrash ==
    /\ wrk = "running"
    /\ wrk' = "stopped"
    /\ UNCHANGED <<sup, grd, hlp, ext, deadline, hlpTimeout, stderrFull, published>>

SupTimeoutOrSignal ==
    /\ sup = "running"
    /\ ~deadline
    /\ deadline' = TRUE
    /\ UNCHANGED <<sup, wrk, grd, hlp, ext, hlpTimeout, stderrFull, published>>

\* Phase 1 of stop(): supervisor sends SIGTERM to worker group.
\* Guardian and SIGTERM-ignoring ext child remain alive during the 50ms grace window.
SupSendTerm ==
    /\ sup = "running"
    /\ (deadline \/ wrk = "stopped")
    /\ sup' = "stopping"
    /\ wrk' = IF wrk \in {"init", "running"} THEN "stopped" ELSE wrk
    /\ hlp' = IF hlp = "running" THEN "stopped" ELSE hlp
    /\ UNCHANGED <<grd, ext, deadline, hlpTimeout, stderrFull, published>>

\* Phase 2 of stop(): supervisor sends SIGKILL to worker group and reaps worker.
\* Non-blocking diagnostic write (stderrFull = TRUE or FALSE) cannot block exit.
SupSendKill ==
    /\ sup = "stopping"
    /\ sup' = "exited"
    /\ wrk' = IF wrk \in {"init", "running"} THEN "stopped" ELSE wrk
    /\ grd' = IF grd = "waiting" THEN "stopped" ELSE grd
    /\ hlp' = IF hlp = "running" THEN "stopped" ELSE hlp
    /\ ext' = IF ext = "running" THEN "stopped" ELSE ext
    /\ UNCHANGED <<deadline, hlpTimeout, stderrFull, published>>

\* On normal worker exit, supervisor force-stops any lingering descendants in the worker group before reaping.
SupReapNormal ==
    /\ sup = "running"
    /\ wrk = "exited"
    /\ sup' = "exited"
    /\ grd' = IF grd = "waiting" THEN "stopped" ELSE grd
    /\ hlp' = IF hlp = "running" THEN "stopped" ELSE hlp
    /\ ext' = IF ext = "running" THEN "stopped" ELSE ext
    /\ UNCHANGED <<wrk, deadline, hlpTimeout, stderrFull, published>>

\* Supervisor may be SIGKILLed either while running or mid-shutdown (between SIGTERM and SIGKILL).
SupSigKill ==
    /\ sup \in {"running", "stopping"}
    /\ sup' = "killed"
    /\ UNCHANGED <<wrk, grd, hlp, ext, deadline, hlpTimeout, stderrFull, published>>

\* Guardian detects supervisor death via lifetime pipe EOF and kills the entire worker process group (SIGTERM -> SIGKILL).
GuardianFire ==
    /\ sup = "killed"
    /\ grd = "waiting"
    /\ grd' = "stopped"
    /\ wrk' = IF wrk = "running" THEN "stopped" ELSE wrk
    /\ hlp' = IF hlp = "running" THEN "stopped" ELSE hlp
    /\ ext' = IF ext = "running" THEN "stopped" ELSE ext
    /\ UNCHANGED <<sup, deadline, hlpTimeout, stderrFull, published>>

HelperWallTimeoutTrigger ==
    /\ hlp = "running"
    /\ ~hlpTimeout
    /\ hlpTimeout' = TRUE
    /\ UNCHANGED <<sup, wrk, grd, hlp, ext, deadline, stderrFull, published>>

\* Non-blocking stderr diagnostic (poll POLLOUT + SIGPIPE ignored) ensures watchdog never blocks even when stderrFull = TRUE.
HelperWatchdogFire ==
    /\ hlp = "running"
    /\ (sup = "killed" \/ wrk \in {"exited", "stopped"} \/ hlpTimeout)
    /\ hlp' = "stopped"
    /\ UNCHANGED <<sup, wrk, grd, ext, deadline, hlpTimeout, stderrFull, published>>

Next ==
    \/ StartWorker
    \/ StartHelper
    \/ StartExtChild
    \/ HelperPass
    \/ HelperFail
    \/ ExtChildExit
    \/ Publish
    \/ WorkerExitNormal
    \/ WorkerCrash
    \/ SupTimeoutOrSignal
    \/ SupSendTerm
    \/ SupSendKill
    \/ SupReapNormal
    \/ SupSigKill
    \/ GuardianFire
    \/ HelperWallTimeoutTrigger
    \/ HelperWatchdogFire

Fairness ==
    /\ WF_vars(SupSendTerm)
    /\ WF_vars(SupSendKill)
    /\ WF_vars(SupReapNormal)
    /\ WF_vars(GuardianFire)
    /\ WF_vars(HelperWatchdogFire)

Spec == Init /\ [][Next]_vars /\ Fairness

Safe ==
    /\ (published => hlp = "exited_ok")
    /\ (sup = "exited" => (wrk \in {"exited", "stopped"} /\ grd # "waiting" /\ hlp # "running" /\ ext # "running"))

NoOrphan ==
    /\ (((sup = "killed" \/ wrk \in {"exited", "stopped"} \/ deadline) /\ (wrk = "running" \/ grd = "waiting" \/ hlp = "running" \/ ext = "running"))
        ~> (wrk \in {"exited", "stopped"} /\ grd # "waiting" /\ hlp # "running" /\ ext # "running"))
    /\ ((hlpTimeout /\ hlp = "running")
        ~> (hlp \in {"exited_ok", "exited_err", "stopped"}))
====
