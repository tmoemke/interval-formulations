/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapEntryParts
public import IntervalSums.AdaptiveCapEntrySplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The binary rule passed to the capacity expansion -/
namespace IntervalSums.MixedPivot.Case
open Machine
noncomputable section

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {t : (i : ι) → Act (D i).X (D i).B}

theorem entry_pt (solve : Bool) (h : PT R x (fun i => (D i).input))
    (a : PT R x (fun i => (D i).raw (t i)))
    (g : PT R x (fun i => (D i).payload solve (t i))) :
    PT R x (fun i => (D i).entry solve (t i)) := by
  have v := by_act h a (fun i => (D i).plan)
    (fun _ _ _ l b e => start_plan l b e)
    (fun _ _ _ _ l b k y r => scan_plan l b k y r)
    (fun _ _ l b => finish_plan l b)
  exact v.left.pair (v.right.left.pair (a.pair (g.pair v.right.right)))

end
end IntervalSums.MixedPivot.Case
