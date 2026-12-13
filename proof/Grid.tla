---- MODULE Grid ----
EXTENDS Naturals
VARIABLES data, transposed, partial, k
Rows == 2
Cols == 3
Cells == (0..2) \X (0..2)
Pos(i,j) == IF transposed THEN <<j,i>> ELSE <<i,j>>
Row(p) == IF transposed THEN p[2] ELSE p[1]
Col(p) == IF transposed THEN p[1] ELSE p[2]
Enabled(i,j) == ~partial \/ j <= i
Value(i,j) == 1+i*Cols+j
Init == /\ transposed \in BOOLEAN /\ partial \in BOOLEAN
        /\ data = [p \in Cells |-> 0] /\ k = 0
Next == /\ UNCHANGED <<transposed,partial>>
        /\ IF k = Rows*Cols THEN UNCHANGED <<k,data>> ELSE
            LET i == k \div Cols
                j == k % Cols
            IN /\ k' = k+1
               /\ data' = IF Enabled(i,j) THEN [data EXCEPT ![Pos(i,j)] = Value(i,j)] ELSE data
Safe == \A p \in Cells :
          LET i == Row(p)
              j == Col(p)
          IN data[p] = IF i<Rows /\ j<Cols /\ i*Cols+j<k /\ Enabled(i,j) THEN Value(i,j) ELSE 0
====
