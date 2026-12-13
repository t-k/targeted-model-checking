namespace Tmc.IrLoop

-- The state includes the write destination, unmodified memory, and caller state.
def run {S : Type} (step : S → S) (start : S) : Nat → S
  | 0 => start
  | i+1 => step (run step start i)

-- If the initial state and transitions match, all states match through termination.
theorem prefixEq {S : Type} (step : S → S) (start : S) (candidate : Nat → S) (n : Nat)
    (base : candidate 0 = start)
    (preserve : ∀ i, i < n → step (candidate i) = candidate (i+1))
    (k : Nat) (hk : k ≤ n) : run step start k = candidate k := by
  induction k with
  | zero => exact base.symm
  | succ k ih =>
    rw [run, ih (Nat.le_of_succ_le hk), preserve k hk]

theorem checks {S : Type} (step : S → S) (start : S) (candidate : Nat → S) (n : Nat)
    (guard safe : S → Prop)
    (base : candidate 0 = start)
    (preserve : ∀ i, i < n → step (candidate i) = candidate (i+1))
    (body : ∀ i, i < n → guard (candidate i) ∧ safe (candidate i))
    (exit : ¬ guard (candidate n)) :
    (∀ i, i < n → guard (run step start i) ∧ safe (run step start i)) ∧
      ¬ guard (run step start n) := by
  constructor
  · intro i hi
    rw [prefixEq step start candidate n base preserve i (Nat.le_of_lt hi)]
    exact body i hi
  · rw [prefixEq step start candidate n base preserve n (Nat.le_refl n)]
    exact exit

end Tmc.IrLoop

namespace Tmc.IrLoop

-- Start the inverse estimate at 1; since the error is squared, the number of correct low bits doubles.
def inverse (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => let x := inverse a n; x * (2 - a*x)

theorem inverseError (a : Int) (n : Nat) :
    1 - a * inverse a n = (1-a)^(2^n : Nat) := by
  induction n with
  | zero => simp [inverse, Int.pow_one]
  | succ n ih =>
    rw [Nat.pow_succ, Int.pow_mul, ← ih, inverse]
    grind

theorem inverse64 (q : Int) :
    (2:Int)^64 ∣ 1 - (2*q+1) * inverse (2*q+1) 6 := by
  rw [inverseError, show 1 - (2*q+1) = 2*(-q) by omega, Int.mul_pow]
  exact Int.dvd_mul_right _ _

end Tmc.IrLoop
