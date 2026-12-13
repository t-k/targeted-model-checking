namespace Tmc.Returns

-- 戻り値とメモリをまとめた状態に対して、合流前後で任意の後続条件が同値になる。
theorem continuation {State : Type} (p q : Prop) [Decidable p] (disjoint : ¬ (p ∧ q))
    (left right : State) (post : State → Prop) :
    ((p ∨ q) → post (if p then left else right)) ↔ ((p → post left) ∧ (q → post right)) := by
  by_cases hp : p
  · have hq : ¬ q := fun h => disjoint ⟨hp, h⟩
    simp [hp, hq]
  · simp [hp]

end Tmc.Returns

namespace Tmc.Returns

-- 区間の両端が同じ回数だけ折り返すなら内部も同じ商を持つ。
theorem sameQuotient (lo x hi m : Nat) (a : lo ≤ x) (b : x ≤ hi)
    (same : lo / m = hi / m) : lo / m = x / m := by
  exact Nat.le_antisymm (Nat.div_le_div_right a)
    (Nat.le_trans (Nat.div_le_div_right b) (Nat.le_of_eq same.symm))

theorem moduloBounds (lo x hi m : Nat) (a : lo ≤ x) (b : x ≤ hi)
    (same : lo / m = hi / m) : lo % m ≤ x % m ∧ x % m ≤ hi % m := by
  have h := sameQuotient lo x hi m a b same
  have first := Nat.mod_add_div lo m
  have middle := Nat.mod_add_div x m
  have last := Nat.mod_add_div hi m
  rw [← h] at middle
  rw [← same] at last
  omega

end Tmc.Returns

namespace Tmc.Returns

-- 各入力が抜ける反復は一つ。終了時のメモリとレジスタの組を同じ条件で選ぶ。
def exits {S : Type} (atExit : Nat → S) (actual : Nat) : Nat → S
  | 0 => atExit 0
  | n+1 => if actual ≤ n then exits atExit actual n else atExit (n+1)

theorem allExits {S : Type} (atExit : Nat → S) (actual n : Nat) (h : actual ≤ n) :
    exits atExit actual n = atExit actual := by
  induction n with
  | zero => have : actual = 0 := by omega
            simp [this, exits]
  | succ n ih =>
    rw [exits]
    split
    · exact ih (by omega)
    · rw [show actual = n+1 by omega]

theorem forward {S V : Type} (read : S → V) (a b : S) (p : Prop) [Decidable p] :
    read (if p then a else b) = if p then read a else read b := by
  split <;> rfl

end Tmc.Returns

namespace Tmc.Switch

-- 宛先を共有するラベルをまとめた後、任意の順で各腕の結果を選んでも同じ状態を得る。
def merge {S : Type} (run : Nat → S) (actual : Nat) (initial : S) : List Nat → S
  | [] => initial
  | a :: rest => if actual = a then run a else merge run actual initial rest

theorem selected {S : Type} (run : Nat → S) (actual : Nat) (initial : S)
    (arms : List Nat) (covered : actual ∈ arms) :
    merge run actual initial arms = run actual := by
  induction arms with
  | nil => simp at covered
  | cons a rest ih =>
    by_cases h : actual = a
    · simp [merge, h]
    · simp only [List.mem_cons, h, false_or] at covered
      simp [merge, h, ih covered]

end Tmc.Switch

namespace Tmc.Switch

-- 新しいラベルへ直接入る入力は初期状態から、直前から来た入力は更新後の状態から実行する。
theorem fallthrough {S : Type} (initial prior : S) (step : S → S) (direct fall : Prop)
    [Decidable direct] (exclusive : ¬(direct ∧ fall)) (post : S → Prop) :
    ((direct ∨ fall) → post (step (if direct then initial else prior))) ↔
    ((direct → post (step initial)) ∧ (fall → post (step prior))) :=
  Tmc.Returns.continuation direct fall exclusive initial prior (fun state => post (step state))

end Tmc.Switch
