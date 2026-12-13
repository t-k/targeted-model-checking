---- MODULE PulseCache ----
EXTENDS Naturals
VARIABLES source, environment, verified, published, phase
Sources == {"original","grouped","wrongC","wrongPulse"}
Generated(s) == IF s = "wrongPulse" THEN "invalid" ELSE "same"
PulseKey == <<environment, Generated(source)>>
CKey == <<environment, source>>
Init == /\ source \in Sources /\ environment \in 1..2
        /\ verified = {} /\ published = {} /\ phase = "start"
Fstar == /\ phase = "start"
         /\ (PulseKey \in verified \/ Generated(source) = "same")
         /\ phase' = "compare"
         /\ UNCHANGED <<source,environment,verified,published>>
Compare == /\ phase = "compare" /\ source # "wrongC"
           /\ phase' = "publish"
           /\ UNCHANGED <<source,environment,verified,published>>
Save == /\ phase = "publish" /\ phase' = "start"
        /\ verified' = verified \cup {PulseKey}
        /\ published' = published \cup {CKey}
        /\ UNCHANGED <<source,environment>>
Restart == /\ source' \in Sources /\ environment' \in 1..2
           /\ phase' = "start"
           /\ UNCHANGED <<verified,published>>
Next == Fstar \/ Compare \/ Save \/ Restart
Safe == /\ (CKey \in published => source \in {"original","grouped"} /\ PulseKey \in verified)
        /\ (PulseKey \in verified => Generated(source) = "same")
        /\ (phase = "publish" => source \in {"original","grouped"})
====
