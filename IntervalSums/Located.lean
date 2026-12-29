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
# Geometry of located leaf paths

Monotone coordinates visit each path in one consecutive block.
Distinct paths in this order decode to disjoint, ordered cells.
Only the containment statement needs the coordinate to start inside
the root cell.
-/
namespace IntervalSums.Anchor.Subdivision

theorem locate_consecutive (n : ℕ) {z : ℕ → ℝ} (hz : Monotone z) (c : Cell) (x : Shape) :
    Consecutive n (fun i => locate (z i) c x) := by
  induction x generalizing c with
  | leaf => exact fun _ _ _ _ _ _ _ => rfl
  | fork l r hl hr =>
    intro i j k hij hjk hk he
    by_cases hₖ : z k < (right c).lo
    · have hⱼ := (hz hjk).trans_lt hₖ
      have hᵢ := (hz hij).trans_lt hⱼ
      simp only [locate,if_pos hᵢ,if_pos hⱼ,if_pos hₖ,List.cons.injEq,true_and] at he ⊢
      exact hl (left c) i j k hij hjk hk he
    by_cases hᵢ : z i < (right c).lo
    · simp [locate,hᵢ,hₖ] at he
    have hⱼ : ¬ z j < (right c).lo := fun h => hᵢ ((hz hij).trans_lt h)
    simp only [locate,if_neg hᵢ,if_neg hⱼ,if_neg hₖ,List.cons.injEq,true_and] at he ⊢
    exact hr (right c) i j k hij hjk hk he

theorem locate_order {v w : ℝ} (h : v ≤ w) (c : Cell) (x : Shape)
    (hne : locate v c x ≠ locate w c x) :
    (follow c (locate v c x)).lo + (follow c (locate v c x)).width ≤
      (follow c (locate w c x)).lo := by
  induction x generalizing c with
  | leaf => exact (hne rfl).elim
  | fork l r hl hr =>
    by_cases hw : w < (right c).lo
    · have hv := h.trans_lt hw
      simp only [locate,if_pos hv,if_pos hw,follow,ne_eq,List.cons.injEq,true_and] at hne ⊢
      exact hl (left c) hne
    by_cases hv : v < (right c).lo
    · simp only [locate,if_pos hv,if_neg hw,follow]
      exact (inside (left c) _).2.trans (inside (right c) _).1
    simp only [locate,if_neg hv,if_neg hw,follow,ne_eq,List.cons.injEq,true_and] at hne ⊢
    exact hr (right c) hne

theorem locate_inside {v : ℝ} {c : Cell} (h : c.Contains v) (x : Shape) :
    (follow c (locate v c x)).Contains v := by
  induction x generalizing c with
  | leaf => exact h
  | fork l r hl hr =>
    rw [locate]
    split
    · exact hl ((half_contains h).1 ‹_›)
    · exact hr ((half_contains h).2 ‹_›)

end IntervalSums.Anchor.Subdivision
