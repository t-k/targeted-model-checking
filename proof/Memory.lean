namespace Tmc.Memory

-- In a half-open representation, only a zero-width position can reach the end.
def within (lo hi pos width : Nat) : Prop := lo ≤ pos ∧ pos + width ≤ hi

theorem narrow (lo hi field len pos width : Nat)
    (parent : within lo hi field len) (child : within field (field + len) pos width) :
    within lo hi pos width := by
  unfold within at *
  omega

theorem onePast (lo hi width : Nat) (positive : width > 0) :
    ¬ within lo hi hi width := by
  unfold within
  omega

theorem narrowNoWrap (lo hi pos len : Nat)
    (parent : within lo hi pos len) (bound : hi < 2^32) :
    pos + len < 2^32 ∧ lo ≤ pos ∧ pos + len ≤ hi := by
  unfold within at parent
  omega

-- Merge byte values and pointer provenance under the same condition; the observation may be any predicate on the pair.
theorem merge {Bytes Tags : Type} (p : Bool) (a b : Bytes) (ta tb : Tags)
    (observe : Bytes → Tags → Prop) :
    observe (if p then a else b) (if p then ta else tb) ↔
    ((p = true → observe a ta) ∧ (p = false → observe b tb)) := by
  cases p <;> simp

-- After enumerating callees, exhaustiveness of candidates and per-candidate checks cover all inputs.
theorem dispatch {Input Target : Type} (reach : Input → Prop) (dest : Input → Target)
    (candidates : List Target) (safe : Input → Target → Prop)
    (covers : ∀ x, reach x → dest x ∈ candidates)
    (checked : ∀ t ∈ candidates, ∀ x, reach x → dest x = t → safe x t) :
    ∀ x, reach x → safe x (dest x) := by
  intro x hx
  exact checked (dest x) (covers x hx) x hx rfl

-- The per-position range expression matches the specification of reading from the pre-transfer array.
def transfer {α : Type} (old source : Nat → α) (dst src n i : Nat) : α :=
  if dst ≤ i ∧ i - dst < n then source (src + (i - dst)) else old i

theorem inside {α : Type} (old source : Nat → α) (dst src n k : Nat) (h : k < n) :
    transfer old source dst src n (dst + k) = source (src + k) := by
  simp [transfer, h]

theorem outside {α : Type} (old source : Nat → α) (dst src n i : Nat)
    (h : i < dst ∨ dst + n ≤ i) : transfer old source dst src n i = old i := by
  unfold transfer
  split <;> first | omega | rfl

-- The choice is fixed by the path condition at read time; re-require the same assumption after merging.
theorem selectOnPath {α : Type} (guard test polarity : Bool) (yes no : α)
    (fact : guard = true → test = polarity) (active : guard = true) :
    (if test then yes else no) = (if polarity then yes else no) := by
  rw [fact active]

-- Round the remaining space down to a multiple of the element stride without exceeding the parent end.
theorem tailExtent (start limit stride : Nat) (inside : start ≤ limit) (positive : 0 < stride) :
    let available := limit - start
    let finish := limit - available % stride
    start ≤ finish ∧ finish ≤ limit ∧ finish - start = stride * (available / stride) ∧
      limit - finish < stride := by
  have div := Nat.mod_add_div (limit - start) stride
  have small := Nat.mod_lt (limit - start) positive
  dsimp
  omega

theorem pointerDistance (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    -(2^63 : Int) ≤ (a : Int) - b ∧ (a : Int) - b < 2^63 := by
  omega

-- Sound over-approximation for SMT-LIB2 bvurem (where bvurem x 0 = x):
-- any model of r = bvurem x d satisfies r ≤ x and (d ≠ 0 → r < d), so UNSAT of the relaxed formula implies UNSAT of the original.
theorem uremRelaxation {w : Nat} (x d : BitVec w) :
    x % d ≤ x ∧ (d ≠ 0#w → x % d < d) := by
  constructor
  · by_cases hd : d = 0#w
    · subst hd
      simp [BitVec.umod_zero]
    · have h1 : (x % d).toNat ≤ x.toNat := Nat.mod_le x.toNat d.toNat
      simpa [BitVec.le_def] using h1
  · intro hd
    have hpos : 0 < d.toNat := by
      cases h : d.toNat with
      | zero =>
        exfalso
        apply hd
        exact BitVec.eq_of_toNat_eq (by simp [h])
      | succ k => omega
    have h2 : (x % d).toNat < d.toNat := Nat.mod_lt x.toNat hpos
    simpa [BitVec.lt_def] using h2

end Tmc.Memory
