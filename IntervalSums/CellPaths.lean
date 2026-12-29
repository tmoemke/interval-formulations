/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CellReadout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Interpreting a pruned path relative to the header

The path includes the choice of the first or the second root cell.
Removing other paths never changes this interpretation.
-/
namespace IntervalSums.Anchor.Subdivision
open Finset
noncomputable section

def follow : Cell → List Bool → Cell
  | c, [] => c
  | c, false :: p => follow (left c) p
  | c, true :: p => follow (right c) p

theorem inside (c : Cell) (p : List Bool) :
    c.lo ≤ (follow c p).lo ∧ (follow c p).lo + (follow c p).width ≤ c.lo + c.width := by
  induction p generalizing c with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons h p ih =>
    cases h
    · refine ⟨(ih (left c)).1,(ih (left c)).2.trans ?_⟩
      simp only [left]
      linarith [c.nonneg]
    · refine ⟨le_trans ?_ (ih (right c)).1,(ih (right c)).2.trans ?_⟩
      · simp only [right]
        linarith [c.nonneg]
      · simp only [right]
        linarith

theorem follow_width (c : Cell) (p : List Bool) :
    (follow c p).width = c.width / 2^p.length := by
  induction p generalizing c with
  | nil => simp [follow]
  | cons h p ih =>
    cases h <;> simp only [follow,ih,left,right,List.length_cons,pow_succ] <;> ring

theorem half_contains {v : ℝ} {c : Cell} (hv : c.Contains v) :
    (v < (right c).lo → (left c).Contains v) ∧
    (¬ v < (right c).lo → (right c).Contains v) := by
  refine ⟨fun h => ⟨hv.1,h⟩,fun h => ⟨le_of_not_gt h,?_⟩⟩
  simp only [right]
  linarith [hv.2]

end
end IntervalSums.Anchor.Subdivision
