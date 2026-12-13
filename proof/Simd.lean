-- Model NEON comparison semantics returning 255 on match and 0 on mismatch.
namespace Simd

abbrev Bytes := Nat → UInt8

def scalar (a b : Bytes) (start len : Nat) : Prop :=
  ∀ i, i < len → a (start + i) = b (start + i)

def minMask (a b : Bytes) (start : Nat) : Nat → Nat
  | 0 => 255
  | n + 1 => min (minMask a b start n)
      (if a (start + n) = b (start + n) then 255 else 0)

theorem mask_correct (a b : Bytes) (start n : Nat) :
    minMask a b start n = 255 ↔ scalar a b start n := by
  induction n with
  | zero => simp [minMask, scalar]
  | succ n ih =>
    rw [minMask]
    have bound : minMask a b start n ≤ 255 := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ k =>
        rw [minMask]
        apply Nat.le_trans (Nat.min_le_right _ _)
        split <;> omega
    constructor
    · intro h i hi
      split at h
      · rename_i eq
        by_cases last : i = n
        · exact last.symm ▸ eq
        · exact ih.mp (by omega) i (by omega)
      · omega
    · intro h
      rw [ite_eq_left (h n (by omega)), ih.mpr (fun i hi => h i (by omega))]
      rfl

-- Delegate any trailing bytes shorter than a full block to scalar comparison.
def vectorized (a b : Bytes) (start len : Nat) : Prop :=
  if len ≥ 16 then
    minMask a b start 16 = 255 ∧ vectorized a b (start + 16) (len - 16)
  else scalar a b start len
termination_by len

theorem vectorized_correct (a b : Bytes) (start len : Nat) :
    vectorized a b start len ↔ scalar a b start len := by
  rw [vectorized]
  split
  · rw [mask_correct, vectorized_correct a b (start + 16) (len - 16)]
    constructor
    · rintro ⟨first, rest⟩ i hi
      by_cases small : i < 16
      · exact first i small
      · have h := rest (i - 16) (by omega)
        rwa [show start + 16 + (i - 16) = start + i by omega] at h
    · intro h
      refine ⟨fun i hi => h i (by omega), ?_⟩
      intro i hi
      rw [Nat.add_assoc]
      exact h (16 + i) (by omega)
  · rfl
termination_by len

end Simd
