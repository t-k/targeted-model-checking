namespace Tmc.Returns

-- 戻り値とメモリをまとめた状態に対して、合流前後で任意の後続条件が同値になる。
theorem continuation {State : Type} (p q : Prop) [Decidable p] (disjoint : ¬ (p ∧ q))
    (left right : State) (post : State → Prop) :
    ((p ∨ q) → post (if p then left else right)) ↔ ((p → post left) ∧ (q → post right)) := by
  by_cases hp : p
  · have hq : ¬ q := fun h => disjoint ⟨hp, h⟩
    simp [hp, hq]
  · simp [hp]

end Tmc.Returns

namespace Tmc.Returns

-- 区間の両端が同じ回数だけ折り返すなら内部も同じ商を持つ。
theorem sameQuotient (lo x hi m : Nat) (a : lo ≤ x) (b : x ≤ hi)
    (same : lo / m = hi / m) : lo / m = x / m := by
  exact Nat.le_antisymm (Nat.div_le_div_right a)
    (Nat.le_trans (Nat.div_le_div_right b) (Nat.le_of_eq same.symm))

theorem moduloBounds (lo x hi m : Nat) (a : lo ≤ x) (b : x ≤ hi)
    (same : lo / m = hi / m) : lo % m ≤ x % m ∧ x % m ≤ hi % m := by
  have h := sameQuotient lo x hi m a b same
  have first := Nat.mod_add_div lo m
  have middle := Nat.mod_add_div x m
  have last := Nat.mod_add_div hi m
  rw [← h] at middle
  rw [← same] at last
  omega

end Tmc.Returns
