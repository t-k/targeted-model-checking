namespace Tmc.Linear

-- Reducing a coefficient by the modulus does not change the low bits of the product.
theorem coefficient (m n x k : Int) (h : n + k = m) :
    (-k * x) % m = (n * x) % m := by
  have hk : -k = n - m := by omega
  rw [hk, Int.sub_mul, Int.sub_emod]
  simp

-- The high and low parts can each be extracted from a concatenated integer.
theorem concat (hi lo m : Nat) (h : lo < m) :
    (hi * m + lo) / m = hi ∧ (hi * m + lo) % m = lo := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

-- If every concrete counterexample persists under relaxation, unsatisfiability of the relaxation implies unsatisfiability of the original.
theorem prune {A B : Type} (actual : A → Prop) (relaxed : B → Prop)
    (lift : A → B) (preserve : ∀ a, actual a → relaxed (lift a))
    (unsat : ¬ ∃ b, relaxed b) : ¬ ∃ a, actual a := by
  rintro ⟨a, h⟩
  exact unsat ⟨lift a, preserve a h⟩

end Tmc.Linear
