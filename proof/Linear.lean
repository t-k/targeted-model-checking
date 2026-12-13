namespace Tmc.Linear

-- 法と同じだけ係数を減らしても、積の下位ビットは変化しない。
theorem coefficient (m n x k : Int) (h : n + k = m) :
    (-k * x) % m = (n * x) % m := by
  have hk : -k = n - m := by omega
  rw [hk, Int.sub_mul, Int.sub_emod]
  simp

-- 連結した整数から上位と下位をそれぞれ取り出せる。
theorem concat (hi lo m : Nat) (h : lo < m) :
    (hi * m + lo) / m = hi ∧ (hi * m + lo) % m = lo := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

-- 任意の具体的反例が緩和後にも存在するなら、緩和の充足不能から元の充足不能を導ける。
theorem prune {A B : Type} (actual : A → Prop) (relaxed : B → Prop)
    (lift : A → B) (preserve : ∀ a, actual a → relaxed (lift a))
    (unsat : ¬ ∃ b, relaxed b) : ¬ ∃ a, actual a := by
  rintro ⟨a, h⟩
  exact unsat ⟨lift a, preserve a h⟩

end Tmc.Linear
