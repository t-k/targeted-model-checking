namespace Tmc.Scan

-- 停止位置がなければ、どの位置から走査を始めても終端を返す。
def first (stop : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => if stop i then i else first stop (i + 1) n

theorem skip (stop tagged : Nat → Bool) (n i : Nat)
    (absent : ¬ ∃ j, i ≤ j ∧ j < i + n ∧ (tagged j ∨ stop j)) :
    first stop i n = i + n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have noStop : ¬ stop i := fun h => absent ⟨i, by omega, by omega, Or.inr h⟩
    have tail : ¬ ∃ j, i + 1 ≤ j ∧ j < i + 1 + n ∧ (tagged j ∨ stop j) := by
      rintro ⟨j, lo, hi, hit⟩
      exact absent ⟨j, by omega, by omega, hit⟩
    rw [first, ite_eq_right noStop, ih (i + 1) tail]
    omega

end Tmc.Scan
