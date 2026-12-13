namespace Tmc.Grid

-- 各座標から反復の組を復元できれば、同じ位置に書ける反復は高々1つである。
theorem unique {I P : Type} (index : I → P) (decode : P → I) (active : I → Prop)
    (restore : ∀ i, active i → decode (index i) = i) (i j : I)
    (hi : active i) (hj : active j) (same : index i = index j) : i = j := by
  rw [← restore i hi, ← restore j hj, same]

-- 選択した位置が書込みの対象であれば必ずその値が復元される。
def lookup {I P V : Type} [DecidableEq P] (index : I → P) (decode : P → I)
    (active : I → Bool) (value : I → V) (old : P → V) (p : P) : V :=
  if active (decode p) ∧ index (decode p) = p then value (decode p) else old p

theorem written {I P V : Type} [DecidableEq P] (index : I → P) (decode : P → I)
    (active : I → Bool) (value : I → V) (old : P → V) (i : I)
    (hi : active i) (restore : decode (index i) = i) :
    lookup index decode active value old (index i) = value i := by
  simp [lookup, restore, hi]

theorem untouched {I P V : Type} [DecidableEq P] (index : I → P) (decode : P → I)
    (active : I → Bool) (value : I → V) (old : P → V) (p : P)
    (absent : ∀ i, active i → index i ≠ p) :
    lookup index decode active value old p = old p := by
  unfold lookup
  split
  · next h => exact False.elim (absent _ h.1 h.2)
  · rfl

end Tmc.Grid
