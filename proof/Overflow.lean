namespace Tmc.Overflow

-- Check whether the mathematical sum or difference is representable on order-preserving shifted intervals.
theorem offset (a b c d x y bias limit : Int)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (add : bias ≤ a + c ∧ b + d ≤ limit + bias) :
    0 ≤ x + y - bias ∧ x + y - bias ≤ limit := by
  omega

theorem subtract (a b c d x y bias limit : Int)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (sub : d ≤ a + bias ∧ b + bias ≤ limit + c) :
    0 ≤ x + bias - y ∧ x + bias - y ≤ limit := by
  omega

-- Fixing one factor determines the endpoint ordering by its sign.
theorem line (a b x y lo hi : Int) (hx : a ≤ x ∧ x ≤ b)
    (ha : lo ≤ a*y ∧ a*y ≤ hi) (hb : lo ≤ b*y ∧ b*y ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  by_cases h : 0 ≤ y
  · exact ⟨Int.le_trans ha.1 (Int.mul_le_mul_of_nonneg_right hx.1 h),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 h) hb.2⟩
  · have hy : 0 ≤ -y := by omega
    have h₁ := Int.mul_le_mul_of_nonneg_right hx.1 hy
    have h₂ := Int.mul_le_mul_of_nonneg_right hx.2 hy
    rw [Int.mul_neg, Int.mul_neg] at h₁ h₂
    omega

theorem corners (a b c d x y lo hi : Int) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (ac : lo ≤ a*c ∧ a*c ≤ hi) (ad : lo ≤ a*d ∧ a*d ≤ hi)
    (bc : lo ≤ b*c ∧ b*c ≤ hi) (bd : lo ≤ b*d ∧ b*d ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  rw [Int.mul_comm x y]
  apply line c d y x lo hi hy
  · rw [Int.mul_comm c x]
    exact line a b x c lo hi hx ac bc
  · rw [Int.mul_comm d x]
    exact line a b x d lo hi hx ad bd

end Tmc.Overflow
