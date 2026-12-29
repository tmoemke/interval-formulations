/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ShapeOrder
public import IntervalSums.CellPaths
public import IntervalSums.LeafBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the refinement from a path

At each fork, equal paths select exactly the marks with equal remaining
paths in the chosen child. Thus the path length determines the remaining
depth and its multiplicity determines the local refinement rule.
-/
namespace IntervalSums.Anchor.Subdivision
open Finset Classical
noncomputable section

variable {z : ℕ → ℝ} {D m L d f n : ℕ} {g : ℝ} {s : Finset ℕ}
    {c : Cell} {x l r : Shape} {K b e : ℕ → Cell}

private theorem merge_grid
    (hl : ∀ i ∈ Lset s z c, let p := fun j => locate (z j) (left c) l
      (p i).length ≤ f ∧ b i = refineCell (follow (left c) (p i))
        (levels D L (f - (p i).length) ((Lset s z c).filter (fun j => p j = p i))) (z i))
    (hr : ∀ i ∈ Rset s z c, let p := fun j => locate (z j) (right c) r
      (p i).length ≤ f ∧ e i = refineCell (follow (right c) (p i))
        (levels D L (f - (p i).length) ((Rset s z c).filter (fun j => p j = p i))) (z i))
    (i : ℕ) (hi : i ∈ s) :
    let p := fun j => locate (z j) c (.fork l r)
    (p i).length ≤ f+1 ∧ merge z c b e i = refineCell (follow c (p i))
      (levels D L (f+1 - (p i).length) (s.filter (fun j => p j = p i))) (z i) := by
  intro p
  by_cases h : z i < (right c).lo
  · have hs : s.filter (fun j => p j = p i) = (Lset s z c).filter
        (fun j => locate (z j) (left c) l = locate (z i) (left c) l) := by
      ext j
      by_cases hj : z j < (right c).lo <;> simp [p,locate,Lset,takeLeft,h,hj]
    have hh := hl i (mem_filter.mpr ⟨hi,h⟩)
    rw [hs]
    simp only [p,locate,if_pos h,List.length_cons,merge,if_pos (show takeLeft z c i from h),
      follow,Nat.succ_sub_succ_eq_sub]
    exact ⟨Nat.succ_le_succ hh.1,hh.2⟩
  have hs : s.filter (fun j => p j = p i) = (Rset s z c).filter
      (fun j => locate (z j) (right c) r = locate (z i) (right c) r) := by
    ext j
    by_cases hj : z j < (right c).lo
    · simp [p,locate,Rset,takeLeft,h,hj]
    simp [p,locate,Rset,takeLeft,h,hj,le_of_not_gt hj]
  have hh := hr i (mem_filter.mpr ⟨hi,h⟩)
  rw [hs]
  simp only [p,locate,if_neg h,List.length_cons,merge,if_neg (show ¬ takeLeft z c i from h),
    follow,Nat.succ_sub_succ_eq_sub]
  exact ⟨Nat.succ_le_succ hh.1,hh.2⟩

theorem Builds.located_grid (h : Builds z D m L g d f s c x K) :
    ∀ i ∈ s, let p := fun j => locate (z j) c x
      (p i).length ≤ f ∧ K i = refineCell (follow c (p i))
        (levels D L (f - (p i).length) (s.filter (fun j => p j = p i))) (z i) := by
  induction h with
  | leaf => simp [locate,follow]
  | fork _ _ _ hl hr => exact merge_grid hl hr

theorem forest_grid
    (hl : Builds z D m L g 0 f (Lset (range n) z c) (left c) l b)
    (hr : Builds z D m L g 0 f (Rset (range n) z c) (right c) r e)
    (i : ℕ) (hi : i < n) :
    let p := fun j => locate (z j) c (.fork l r)
    (p i).length ≤ f+1 ∧ merge z c b e i = refineCell (follow c (p i))
      (levels D L (f+1 - (p i).length) (block n p i)) (z i) :=
  merge_grid hl.located_grid hr.located_grid i (mem_range.mpr hi)

end
end IntervalSums.Anchor.Subdivision
