namespace Tmc

-- For any initial value and fixed stride, the remainder at each iteration matches the closed form.
def iterate (x d m : Nat) : Nat → Nat
  | 0 => x % m
  | n+1 => (iterate x d m n + d) % m

theorem affine (x d m n : Nat) : iterate x d m n = (x + n * d) % m := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, ih, Nat.succ_mul, ← Nat.add_assoc, Nat.mod_add_mod]

-- Unsigned addition can be narrowed by intervals only when even the maximum values do not wrap around.
theorem addRange (a b loA loB hiA hiB : Nat)
    (ha : loA ≤ a ∧ a ≤ hiA) (hb : loB ≤ b ∧ b ≤ hiB)
    (safe : hiA + hiB < 2^32) :
    loA + loB ≤ (a+b) % 2^32 ∧ (a+b) % 2^32 ≤ hiA+hiB := by
  rw [Nat.mod_eq_of_lt (by omega : a + b < 2^32)]
  omega

-- The interval of a merged branch value encloses both paths.
theorem joinRange (p : Bool) (a b la lb ha hb : Nat)
    (left : la ≤ a ∧ a ≤ ha) (right : lb ≤ b ∧ b ≤ hb) :
    min la lb ≤ (if p then a else b) ∧ (if p then a else b) ≤ max ha hb := by
  cases p <;> simp <;> omega
end Tmc

namespace Tmc

-- Define the sum of k consecutive integers starting from 0.
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n

theorem twiceTriangle (n : Nat) : 2 * triangle n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega

-- Dividing the low 33 bits of the product by 2 yields the low 32 bits of the triangular number.
theorem triangleBits (n : Nat) :
    n * (n-1) % (2^33) / 2 = triangle n % (2^32) := by
  have h : n * (n-1) = 2 * triangle n := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := twiceTriangle n
    omega
  rw [h]
  omega

def quadratic (x d e m : Nat) : Nat → Nat
  | 0 => x % m
  | n+1 => (quadratic x d e m n + (d + n*e)) % m

theorem differences (x d e m n : Nat) :
    quadratic x d e m n = (x + n*d + triangle n*e) % m := by
  induction n with
  | zero => simp [quadratic, triangle]
  | succ n ih =>
    rw [quadratic, ih, Nat.mod_add_mod, triangle, Nat.succ_mul, Nat.add_mul]
    congr 1
    omega

-- Apply any verified single step up to the actual iteration count.
theorem summary {S : Type} (step : S → S) (initial : S)
    (candidate : Nat → Nat → S) (limit : Nat)
    (base : candidate 0 0 = initial)
    (preserved : ∀ k t, k < limit → step (candidate k t) = candidate (k+1) (t+k)) :
    ∀ k, k ≤ limit → Nat.repeat step k initial = candidate k (triangle k) := by
  intro k
  induction k with
  | zero => intro _; exact base.symm
  | succ n ih =>
    intro h
    rw [Nat.repeat, ih (by omega), triangle, preserved n _ (by omega)]

end Tmc

namespace Tmc

-- Let gap be the distance from the start position to the bound, switching the iteration range based on strictness.
theorem strictCount (k gap stride : Nat) (positive : 0 < stride) :
    k < (gap + stride - 1) / stride ↔ k * stride < gap := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le positive, Nat.succ_mul]
  omega

theorem inclusiveCount (k gap stride : Nat) (positive : 0 < stride) :
    k < (gap + stride) / stride ↔ k * stride ≤ gap := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le positive, Nat.succ_mul]
  omega

-- If the distance to the final update fits in the remaining room, no intermediate step wraps around.
theorem noWrap (k count stride room : Nat) (within : k ≤ count)
    (last : count * stride ≤ room) : k * stride ≤ room :=
  Nat.le_trans (Nat.mul_le_mul_right stride within) last

end Tmc
