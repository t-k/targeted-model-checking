namespace Tmc.IrLoop

-- 状態には書き込み先、更新しないメモリ、呼出し元の状態を含める。
def run {S : Type} (step : S → S) (start : S) : Nat → S
  | 0 => start
  | i+1 => step (run step start i)

-- 初期状態と遷移が一致すれば終了時まで全状態が一致する。
theorem prefixEq {S : Type} (step : S → S) (start : S) (candidate : Nat → S) (n : Nat)
    (base : candidate 0 = start)
    (preserve : ∀ i, i < n → step (candidate i) = candidate (i+1))
    (k : Nat) (hk : k ≤ n) : run step start k = candidate k := by
  induction k with
  | zero => exact base.symm
  | succ k ih =>
    rw [run, ih (Nat.le_of_succ_le hk), preserve k hk]

theorem checks {S : Type} (step : S → S) (start : S) (candidate : Nat → S) (n : Nat)
    (guard safe : S → Prop)
    (base : candidate 0 = start)
    (preserve : ∀ i, i < n → step (candidate i) = candidate (i+1))
    (body : ∀ i, i < n → guard (candidate i) ∧ safe (candidate i))
    (exit : ¬ guard (candidate n)) :
    (∀ i, i < n → guard (run step start i) ∧ safe (run step start i)) ∧
      ¬ guard (run step start n) := by
  constructor
  · intro i hi
    rw [prefixEq step start candidate n base preserve i (Nat.le_of_lt hi)]
    exact body i hi
  · rw [prefixEq step start candidate n base preserve n (Nat.le_refl n)]
    exact exit

end Tmc.IrLoop
