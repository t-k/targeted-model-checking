namespace Tmc.Array

-- 書き込みのあった位置だけを、添字から復元した反復番号で参照する。
def written {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (k p : Nat) : V :=
  if inverse p < k ∧ enabled (inverse p) ∧ index (inverse p) = p
  then value (inverse p) else initial p

theorem empty {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (p : Nat) :
    written initial value index inverse enabled 0 p = initial p := by
  simp [written]

theorem advance {V : Type} (initial value : Nat → V) (index inverse : Nat → Nat)
    (enabled : Nat → Bool) (k p : Nat)
    (restore : enabled k → inverse (index k) = k) :
    written initial value index inverse enabled (k+1) p =
      if enabled k ∧ index k = p then value k
      else written initial value index inverse enabled k p := by
  by_cases h : enabled k ∧ index k = p
  · have hi : inverse p = k := h.2 ▸ restore h.1
    rw [ite_eq_left h]
    simp only [written, hi, Nat.lt_succ_self, h.1, h.2, and_self, ite_true]
  · rw [ite_eq_right h]
    unfold written
    by_cases hi : inverse p = k
    · simp [hi, h]
    · have same : inverse p < k+1 ↔ inverse p < k := by omega
      simp [same]

end Tmc.Array

namespace Tmc.Array

-- 固定要素に対する更新は反復回数0の値と各反復後の値を区別する。
def accumulated {V : Type} (initial value : Nat → V) (atIndex count p : Nat) : V :=
  if count ≠ 0 ∧ p = atIndex then value (count-1) else initial p

theorem accumulateStep {V : Type} (initial value : Nat → V) (atIndex k p : Nat) :
    accumulated initial value atIndex (k+1) p =
      if p = atIndex then value k else accumulated initial value atIndex k p := by
  by_cases h : p = atIndex <;> simp [accumulated, h]

-- 逆元の誤差を二乗する更新。32ビットへの切り詰めは別途検査する。
theorem refineInverse (odd factor : Int) :
    1 - odd * (factor * (2 - odd * factor)) = (1 - odd * factor) * (1 - odd * factor) := by
  grind

end Tmc.Array
