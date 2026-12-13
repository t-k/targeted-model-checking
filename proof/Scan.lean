namespace Tmc.Scan

-- If there is no stop position, scanning from any starting point returns the end.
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

-- Independent of how the candidate is constructed: it suffices that no earlier stop exists and the candidate is a stop or the interval end.
theorem certified (stop : Nat → Bool) (n i k : Nat)
    (inside : i ≤ k ∧ k ≤ i + n)
    (hit : k = i + n ∨ stop k)
    (prior : ∀ j, i ≤ j → j < k → ¬ stop j) :
    first stop i n = k := by
  induction n generalizing i with
  | zero => simp [first]; omega
  | succ n ih =>
    by_cases here : i = k
    · have h : stop i := by
        rcases hit with last | matched
        · omega
        · exact here.symm ▸ matched
      simp [first, h, ← here]
    · have cont := prior i (by omega) (by omega)
      rw [first, ite_eq_right cont]
      apply ih (i + 1) (by omega)
      · exact hit.imp_left (by omega)
      · exact fun j lo hi => prior j (by omega) hi

end Tmc.Scan
