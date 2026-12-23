---- MODULE Settle ----
\* The engine leaves one reply file per entry. The tool reads them all and then reports and journals the verdicts one by
\* one. A global timeout may strike at any moment; the supervisor then adds what the journal lacks from the replies, where
\* caching a proof may fail. Every finished entry must end up in the report.
EXTENDS Naturals, FiniteSets
CONSTANTS Entries, KeepReplies, IsolateFailures
VARIABLES phase, finished, replies, journal, report
vars == <<phase,finished,replies,journal,report>>
All == 1..Entries
Init == phase = "verify" /\ finished = {} /\ replies = {} /\ journal = {} /\ report = {}
Reply(e) == /\ phase = "verify" /\ e \notin finished
            /\ finished' = finished \cup {e} /\ replies' = replies \cup {e} /\ UNCHANGED <<phase,journal,report>>
Read == /\ phase = "verify" /\ finished = All
        /\ phase' = "report" /\ replies' = (IF KeepReplies THEN replies ELSE {}) /\ UNCHANGED <<finished,journal,report>>
Journal(e) == /\ phase = "report" /\ journal = 1..(e-1)
              /\ journal' = journal \cup {e} /\ UNCHANGED <<phase,finished,replies,report>>
Done == /\ phase = "report" /\ journal = All
        /\ phase' = "done" /\ report' = journal /\ UNCHANGED <<finished,replies,journal>>
\* Any subset of the recovered entries may fail to be cached.
Timeout == /\ phase \in {"verify","report"}
           /\ \E uncached \in SUBSET (replies \ journal) :
                report' = journal \cup (IF uncached # {} /\ ~IsolateFailures THEN {} ELSE replies)
           /\ phase' = "done" /\ UNCHANGED <<finished,replies,journal>>
Next == (\E e \in All : Reply(e) \/ Journal(e)) \/ Read \/ Done \/ Timeout \/ (phase = "done" /\ UNCHANGED vars)
Safe == phase = "done" => report = finished
====
