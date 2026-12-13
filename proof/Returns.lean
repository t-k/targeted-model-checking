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
