---- MODULE Toolchain ----
EXTENDS Naturals
VARIABLES published, helper, staged, reader
Versions == 1..3
Init == /\ published = {1} /\ helper = 1 /\ staged = 0 /\ reader = 1
Build(v) ==
    /\ staged' = v /\ UNCHANGED <<published, helper, reader>>
Install ==
    /\ staged # 0 /\ published' = published \cup {staged}
    /\ UNCHANGED <<staged, helper, reader>>
Commit ==
    /\ staged \in published /\ helper' = staged /\ staged' = 0
    /\ UNCHANGED <<published, reader>>
Read == /\ reader' = helper /\ UNCHANGED <<published, helper, staged>>
Next == (\E v \in Versions \cup {0} : Build(v)) \/ Install \/ Commit \/ Read
\* 中断で一時出力を失っても公開済みと使用中のヘルパーは対応するライブラリを参照できる。
Safe == /\ helper \in published /\ reader \in published /\ published \subseteq Versions
====
