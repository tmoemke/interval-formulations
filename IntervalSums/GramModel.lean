/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A specification with the height of the computed scale table

Only the height enters enumeration bounds and loop limits. All other
fields of the real reduction are used solely in types and proofs.
-/
namespace IntervalSums.Signed.Gram.Input
open Scale.Rational

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    {P : Instance n A S I Z} {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)

noncomputable def model : Scale.Reduction n (Scale.scales P) (ε:ℝ) :=
  let v := (d.reduction ε q hn he he').choose
  let h := (d.reduction ε q hn he he').choose_spec
  { H := (d.plan ε q).height
    unit := v.unit
    scale := v.scale
    short := h.height.le.trans v.short
    inRange := by rw [h.height]; exact v.inRange
    fits := by rw [h.height]; exact v.fits
    error := v.error }

theorem «matches» : Matches (d.plan ε q) (d.model ε q hn he he') :=
  let h := (d.reduction ε q hn he he').choose_spec
  ⟨rfl,h.scale,h.unit,h.level⟩

end IntervalSums.Signed.Gram.Input
