namespace Tmc

-- 任意の初期値と固定差分について、各反復での剰余と閉形式が一致する。
def iterate (x d m : Nat) : Nat → Nat
  | 0 => x % m
  | n+1 => (iterate x d m n + d) % m

theorem affine (x d m n : Nat) : iterate x d m n = (x + n * d) % m := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, ih, Nat.succ_mul, ← Nat.add_assoc, Nat.mod_add_mod]

-- unsigned加算を区間で狭めてよいのは、最大値でも折り返さない場合。
theorem addRange (a b loA loB hiA hiB : Nat)
    (ha : loA ≤ a ∧ a ≤ hiA) (hb : loB ≤ b ∧ b ≤ hiB)
    (safe : hiA + hiB < 2^32) :
    loA + loB ≤ (a+b) % 2^32 ∧ (a+b) % 2^32 ≤ hiA+hiB := by
  rw [Nat.mod_eq_of_lt (by omega : a + b < 2^32)]
  omega

-- 分岐を合流した値の区間はどちらの経路も含む。
theorem joinRange (p : Bool) (a b la lb ha hb : Nat)
    (left : la ≤ a ∧ a ≤ ha) (right : lb ≤ b ∧ b ≤ hb) :
    min la lb ≤ (if p then a else b) ∧ (if p then a else b) ≤ max ha hb := by
  cases p <;> simp <;> omega
end Tmc
