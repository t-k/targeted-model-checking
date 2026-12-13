namespace Tmc.Array

-- Reference only written positions using the iteration index recovered from the subscript.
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

namespace Tmc.Array

-- Updates to a fixed element distinguish the value at iteration 0 from the value after each iteration.
def accumulated {V : Type} (initial value : Nat → V) (atIndex count p : Nat) : V :=
  if count ≠ 0 ∧ p = atIndex then value (count-1) else initial p

theorem accumulateStep {V : Type} (initial value : Nat → V) (atIndex k p : Nat) :
    accumulated initial value atIndex (k+1) p =
      if p = atIndex then value k else accumulated initial value atIndex k p := by
  by_cases h : p = atIndex <;> simp [accumulated, h]

-- Update that squares the inverse error; 32-bit truncation is checked separately.
theorem refineInverse (odd factor : Int) :
    1 - odd * (factor * (2 - odd * factor)) = (1 - odd * factor) * (1 - odd * factor) := by
  grind

end Tmc.Array
