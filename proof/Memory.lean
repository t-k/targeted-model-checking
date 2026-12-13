namespace Tmc.Memory

-- 先頭を含み末尾を含まない表現では、幅0の位置だけが末尾に到達できる。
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

-- バイトとポインタの由来を同じ条件で合流する。観測は組に対する任意の述語でよい。
theorem merge {Bytes Tags : Type} (p : Bool) (a b : Bytes) (ta tb : Tags)
    (observe : Bytes → Tags → Prop) :
    observe (if p then a else b) (if p then ta else tb) ↔
    ((p = true → observe a ta) ∧ (p = false → observe b tb)) := by
  cases p <;> simp

-- 呼び出し先を列挙した後、候補漏れがないことと各候補での検査から全入力を覆う。
theorem dispatch {Input Target : Type} (reach : Input → Prop) (dest : Input → Target)
    (candidates : List Target) (safe : Input → Target → Prop)
    (covers : ∀ x, reach x → dest x ∈ candidates)
    (checked : ∀ t ∈ candidates, ∀ x, reach x → dest x = t → safe x t) :
    ∀ x, reach x → safe x (dest x) := by
  intro x hx
  exact checked (dest x) (covers x hx) x hx rfl

-- 位置ごとの範囲式は、転送前の配列から読み取る仕様と一致する。
def transfer {α : Type} (old source : Nat → α) (dst src n i : Nat) : α :=
  if dst ≤ i ∧ i - dst < n then source (src + (i - dst)) else old i

theorem inside {α : Type} (old source : Nat → α) (dst src n k : Nat) (h : k < n) :
    transfer old source dst src n (dst + k) = source (src + k) := by
  simp [transfer, h]

theorem outside {α : Type} (old source : Nat → α) (dst src n i : Nat)
    (h : i < dst ∨ dst + n ≤ i) : transfer old source dst src n i = old i := by
  unfold transfer
  split <;> first | omega | rfl

-- 読み出した時点の経路条件で選択肢が確定する。合流後は同じ仮定を要求し直す。
theorem selectOnPath {α : Type} (guard test polarity : Bool) (yes no : α)
    (fact : guard = true → test = polarity) (active : guard = true) :
    (if test then yes else no) = (if polarity then yes else no) := by
  rw [fact active]

-- 親の末尾を越えず、残りを要素幅の倍数まで切り下げる。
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

end Tmc.Memory
