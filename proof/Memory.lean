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

end Tmc.Memory
