namespace Tmc.Floating

-- 経路条件の下で別のビット列が不可能な場合だけ、後続の観測に定数を代入できる。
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

-- 整数の絶対値が仮数の幅に収まれば、2進有効数字を捨てずに表現できる。
def representable (precision n : Nat) : Prop :=
  ∃ significand exponent : Nat, significand < 2^precision ∧ n = significand * 2^exponent

theorem fits (width precision n : Nat) (fitsWidth : n < 2^width)
    (precise : width ≤ precision) : representable precision n := by
  refine ⟨n, 0, ?_, by simp⟩
  exact Nat.lt_of_lt_of_le fitsWidth (Nat.pow_le_pow_right (by decide) precise)

end Tmc.Floating
