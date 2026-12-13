namespace Tmc.Threads

-- If the set of reachable successor states is identical, a previously checked result for the remaining depth can be reused.
def safe {State : Type} (step : State → State → Prop) (ok : State → Prop) :
    Nat → State → Prop
  | 0, s => ok s
  | n+1, s => ok s ∧ ∀ t, step s t → safe step ok n t

theorem reuse {State Key : Type} (step : State → State → Prop) (ok : State → Prop)
    (key : State → Key)
    (same : ∀ a b, key a = key b → (ok a ↔ ok b))
    (next : ∀ a b t, key a = key b → step b t → ∃ u, step a u ∧ key u = key t)
    (depth : Nat) (a b : State) (eq : key a = key b) :
    safe step ok depth a → safe step ok depth b := by
  induction depth generalizing a b with
  | zero => exact (same a b eq).mp
  | succ n ih =>
    intro h
    refine ⟨(same a b eq).mp h.1, ?_⟩
    intro t ht
    obtain ⟨u, hu, he⟩ := next a b t eq ht
    exact ih u t he (h.2 u hu)

-- The result of atomic addition is independent of worker order.
theorem commute (v a b modulus : Nat) :
    ((v + a) % modulus + b) % modulus = ((v + b) % modulus + a) % modulus := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

-- Incorporating the clock received on synchronization preserves both histories.
theorem acquire (before published : Nat) :
    before ≤ max before published ∧ published ≤ max before published := by omega

end Tmc.Threads

-- Even if the child inherits the creation clock, it has not yet synchronized with subsequent writes to the output target.
theorem Tmc.Threads.creatorOutput (snapshot : Nat) :
    snapshot < snapshot + 1 ∧ max snapshot (snapshot + 1) = snapshot + 1 := by omega

-- A read up to and including a stop position and a length-bounded span denote the same set of positions.
theorem Tmc.Threads.scanSpan (first limit pos : Nat) :
    pos < (if first < limit then first + 1 else limit) ↔ pos < limit ∧ pos ≤ first := by
  split <;> omega

-- Even when empty intervals are possible, intervals overlap if and only if they actually share a byte.
theorem Tmc.Threads.overlap (a b n m : Nat) :
    (n ≠ 0 ∧ m ≠ 0 ∧ a < b + m ∧ b < a + n) ↔
      ∃ i, a ≤ i ∧ i < a + n ∧ b ≤ i ∧ i < b + m := by
  constructor
  · intro h
    exact ⟨max a b, by omega⟩
  · rintro ⟨i, h⟩
    omega

-- Queries that do not otherwise reference the dividend cover the full residue range via representatives.
theorem Tmc.Threads.residue (d : Nat) (hd : 0 < d) (p : Nat → Prop) :
    (∃ x, p (x % d)) ↔ ∃ x, x < d ∧ p x := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x % d, Nat.mod_lt x hd, h⟩
  · rintro ⟨x, lt, h⟩
    exact ⟨x, by rwa [Nat.mod_eq_of_lt lt]⟩

-- If a new publication advances no component, there is no need to split paths on whether an acquire occurred.
theorem Tmc.Threads.skipAcquire {α : Type} (now published : α → Nat)
    (seen : ∀ i, published i ≤ now i) :
    (fun i => max (now i) (published i)) = now := by
  funext i
  have bound := seen i
  omega

-- Executing the matching branch and resuming the mismatch branch partition the inputs satisfying the original path condition.
theorem Tmc.Threads.replay (guard hit : Prop) :
    ((guard ∧ hit) ∨ (guard ∧ ¬ hit) ↔ guard) ∧
    ¬ ((guard ∧ hit) ∧ (guard ∧ ¬ hit)) := by
  by_cases h : hit <;> simp [h]

-- A new input keyed by worker and call number can be chosen freely while preserving all prior wake outcomes.
theorem Tmc.Threads.freshWake (inputs : Nat × Nat → Bool) (worker call : Nat) (outcome : Bool) :
    ∃ next : Nat × Nat → Bool, next (worker, call) = outcome ∧
      ∀ w n, w ≠ worker ∨ n < call → next (w, n) = inputs (w, n) := by
  refine ⟨fun p => if p = (worker, call) then outcome else inputs p, by simp, ?_⟩
  intro w n earlier
  have distinct : (w, n) ≠ (worker, call) := by
    intro eq
    cases eq
    simp at earlier
  simp [distinct]

namespace Tmc.Threads

-- Model an operation that reads only unpublished thread-local state.
def localStep {α : Type} (s : Nat → α) (worker : Nat) (op : α → α) : Nat → α :=
  fun i => if i = worker then op (s i) else s i

-- Values of other threads are unchanged, and swapping the order of two operations yields the same final state.
theorem independentLocals {α : Type} (s : Nat → α) (a b : Nat) (f g : α → α) (ne : a ≠ b) :
    localStep s a f b = s b ∧ localStep s b g a = s a ∧
    localStep (localStep s a f) b g = localStep (localStep s b g) a f := by
  refine ⟨by simp [localStep, Ne.symm ne], by simp [localStep, ne], ?_⟩
  funext i
  by_cases ha : i = a
  · subst i
    simp [localStep, ne]
  · by_cases hb : i = b
    · subst i
      simp [localStep, ha]
    · simp [localStep, ha, hb]

end Tmc.Threads
