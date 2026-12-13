namespace Tmc.Threads

-- 実行可能な後続状態の集合が同一なら、一度検査した残りの深さの結果を再利用できる。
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

-- 不可分な加算の結果はワーカーの順序に依存しない。
theorem commute (v a b modulus : Nat) :
    ((v + a) % modulus + b) % modulus = ((v + b) % modulus + a) % modulus := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

-- 同期で受け取った時刻を取り込むと、両方の履歴が保存される。
theorem acquire (before published : Nat) :
    before ≤ max before published ∧ published ≤ max before published := by omega

end Tmc.Threads

-- 作成時の時計を子が受け取っても、その直後の出力先書込みにはまだ同期していない。
theorem Tmc.Threads.creatorOutput (snapshot : Nat) :
    snapshot < snapshot + 1 ∧ max snapshot (snapshot + 1) = snapshot + 1 := by omega

-- 停止位置を含む読取りと、長さで制限した範囲は同じ位置集合を表す。
theorem Tmc.Threads.scanSpan (first limit pos : Nat) :
    pos < (if first < limit then first + 1 else limit) ↔ pos < limit ∧ pos ≤ first := by
  split <;> omega

-- 空区間が含まれるときも、実際に共有するバイトがある場合に限って重なる。
theorem Tmc.Threads.overlap (a b n m : Nat) :
    (n ≠ 0 ∧ m ≠ 0 ∧ a < b + m ∧ b < a + n) ↔
      ∃ i, a ≤ i ∧ i < a + n ∧ b ≤ i ∧ i < b + m := by
  constructor
  · intro h
    exact ⟨max a b, by omega⟩
  · rintro ⟨i, h⟩
    omega

-- ほかに被除数を参照しない問合せでは剰余の全域を代表値で網羅する。
theorem Tmc.Threads.residue (d : Nat) (hd : 0 < d) (p : Nat → Prop) :
    (∃ x, p (x % d)) ↔ ∃ x, x < d ∧ p x := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x % d, Nat.mod_lt x hd, h⟩
  · rintro ⟨x, lt, h⟩
    exact ⟨x, by rwa [Nat.mod_eq_of_lt lt]⟩

-- 新しい公開でどの成分も進まない場合は、取得の有無で経路を分ける必要がない。
theorem Tmc.Threads.skipAcquire {α : Type} (now published : α → Nat)
    (seen : ∀ i, published i ≤ now i) :
    (fun i => max (now i) (published i)) = now := by
  funext i
  have bound := seen i
  omega

-- 一致側の実行と不一致側の再開で、元の経路条件の入力を重複なく網羅する。
theorem Tmc.Threads.replay (guard hit : Prop) :
    ((guard ∧ hit) ∨ (guard ∧ ¬ hit) ↔ guard) ∧
    ¬ ((guard ∧ hit) ∧ (guard ∧ ¬ hit)) := by
  by_cases h : hit <;> simp [h]

-- スレッドと呼び出し番号で決まる新しい入力は、先行する全ての起床結果を保ったまま自由に選べる。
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

-- 公開されていないスレッド固有の状態だけを読む操作をモデル化する。
def localStep {α : Type} (s : Nat → α) (worker : Nat) (op : α → α) : Nat → α :=
  fun i => if i = worker then op (s i) else s i

-- 別のスレッドの値は変化せず、二つの操作の順序を交換しても最終状態が一致する。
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
