namespace Tmc.Floating

-- A constant can be substituted into subsequent observations only when no other bit pattern is possible under the path condition.
theorem propagate {Input Value : Type} (reachable : Input → Prop)
    (value : Input → Value) (constant : Value)
    (unique : ¬ ∃ x, reachable x ∧ value x ≠ constant)
    (observe : Input → Value → Prop) :
    (∀ x, reachable x → observe x (value x)) ↔
    (∀ x, reachable x → observe x constant) := by
  have same : ∀ x, reachable x → value x = constant := by
    intro x hx
    apply Classical.byContradiction
    intro h
    exact unique ⟨x, hx, h⟩
  constructor
  · intro h x hx
    rw [← same x hx]
    exact h x hx
  · intro h x hx
    rw [same x hx]
    exact h x hx

-- If an integer's magnitude fits within the significand width, it can be represented without dropping binary significant bits.
def representable (precision n : Nat) : Prop :=
  ∃ significand exponent : Nat, significand < 2^precision ∧ n = significand * 2^exponent

theorem fits (width precision n : Nat) (fitsWidth : n < 2^width)
    (precise : width ≤ precision) : representable precision n := by
  refine ⟨n, 0, ?_, by simp⟩
  exact Nat.lt_of_lt_of_le fitsWidth (Nat.pow_le_pow_right (by decide) precise)

end Tmc.Floating
