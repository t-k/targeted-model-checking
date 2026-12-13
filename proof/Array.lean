namespace Tmc.Array

-- 書き込みのあった位置だけを、添字から復元した反復番号で参照する。
def written {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (k p : Nat) : V :=
  if inverse p < k ∧ enabled (inverse p) ∧ index (inverse p) = p
  then value (inverse p) else initial p

theorem empty {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (p : Nat) :
    written initial value index inverse enabled 0 p = initial p := by
  simp [written]

theorem advance {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (k p : Nat)
    (restore : enabled k → inverse (index k) = k) :
    written initial value index inverse enabled (k+1) p =
      if enabled k ∧ index k = p then value k
      else written initial value index inverse enabled k p := by
  by_cases h : enabled k ∧ index k = p
  · have hi : inverse p = k := h.2 ▸ restore h.1
    rw [ite_eq_left h]
    simp only [written, hi, Nat.lt_succ_self, h.1, h.2, and_self, ite_true]
  · rw [ite_eq_right h]
    unfold written
    by_cases hi : inverse p = k
    · simp [hi, h]
    · have same : inverse p < k+1 ↔ inverse p < k := by omega
      simp [same]

end Tmc.Array
