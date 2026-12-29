/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing a function of one raw label

The rounded positions are ordered by mark index. A function of
the prefix count is therefore a sum of first differences, each
multiplied by one comparison. No product of automata over the
different mark indices is needed.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Finset Classical Comparison.Pivot.Band Upper.NamedKey.GridFit
noncomputable section

variable {a D f : ℕ} {z : ℕ → ℝ} {g : ℝ} {c : Cell}
    (W : Witness z D a (localBits D) f (perfect a).size g c)

def anchor (i : ℕ) := (merge z c W.b W.e i).lo

theorem anchor_mono (hz : Monotone z) {i j : ℕ} (h : i ≤ j) (hj : j < (perfect a).size) :
    W.anchor i ≤ W.anchor j := by
  let V := W.valid (localBits_cover D)
  have hi := mem_range.mpr (h.trans_lt hj)
  have hj' := mem_range.mpr hj
  unfold anchor
  rcases V.apart i hi j hj' with he|hl|hr
  · rw [he]
  · exact (le_add_of_nonneg_right (Cell.nonneg _)).trans hl
  · exact False.elim (not_lt_of_ge ((V.placed i hi).1.trans (hz h)) ((V.placed j hj').2.trans_le hr))

theorem prefix_eq (x : ℝ) :
    pivotCount W.positions x =
      ((range (perfect a).size).filter fun i => W.anchor i ≤ x).card := by
  have he : pivotCount W.positions x =
      ∑ i : Fin (perfect a).size, if W.anchor i.val ≤ x then 1 else 0 := by
    exact Equiv.sum_comp (rankEquiv (perfect a))
      (fun i => if W.anchor i.val ≤ x then (1:ℕ) else 0)
  rw [he,Fin.sum_univ_eq_sum_range (fun i => if W.anchor i ≤ x then (1:ℕ) else 0)]
  simp

theorem prefix_range (hz : Monotone z) (x : ℝ) :
    ((range (perfect a).size).filter fun i => W.anchor i ≤ x) =
      range (pivotCount W.positions x) := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    rw [mem_range,W.prefix_eq]
    have hs : range (j+1) ⊆ ((range (perfect a).size).filter fun i => W.anchor i ≤ x) := by
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt (mem_range.mp hj)),
        (W.anchor_mono hz h (mem_range.mp hj)).trans hx⟩
    simpa only [card_range] using! card_le_card hs
  rw [card_range,W.prefix_eq]

theorem evaluate_count (hz : Monotone z) (x : ℝ) (F : ℕ → ℚ) :
    F (pivotCount W.positions x) = F 0 +
      ∑ i ∈ range (perfect a).size, if W.anchor i ≤ x then F (i+1)-F i else 0 := by
  rw [← sum_filter,W.prefix_range hz x,sum_range_sub]
  ring

end
end IntervalSums.Anchor.Subdivision.Witness

