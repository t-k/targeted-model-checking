namespace Tmc.Quotient

-- Even when incrementing the threshold by 1, the double-width product does not wrap around.
theorem wide (m x d : Nat) (hx : x < m) (hd : d < m) (step : Bool) :
    (if step then x + 1 else x) * d < m * m := by
  have h : (if step then x + 1 else x) ≤ m := by split <;> omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h) (Nat.mul_lt_mul_of_pos_left hd (by omega))

-- Includes bit-vector division returning the maximum value when the divisor is 0.
theorem lower (m x n d : Nat) (hx : x < m) (hn : n < m) (step : Bool) :
    let k := if step then x + 1 else x
    let q := if d = 0 then m - 1 else n / d
    k ≤ q ↔ (step = false ∨ x ≠ m - 1) ∧ k * d ≤ n := by
  by_cases h : d = 0
  · subst d
    cases step <;> simp <;> omega
  · have hd : 0 < d := by omega
    have hq : n / d < m := Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn
    simp only [ite_eq_right h, ← Nat.le_div_iff_mul_le hd]
    cases step <;> simp <;> omega

end Tmc.Quotient
