/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchPoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a fixed verification position

A position can be specified by the tuple and its header before the word
and shift are known. Any full observation at that position determines
the proxy vector, including when several computations read it.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Watch
open Classical GridFit Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
variable {m e P : ℕ} {Ω Y : Type} (D : Watch m e P Ω Y) (s : Fin e × Route m)
    (k : Fin (Full.cap m))

def forecastAt (z : D.Transcript) : Fin (perfect (m-k.val/2)).size → ℝ :=
  if h : ∃ y, D.slot y = s ∧ (D.slot y).2.1 = k ∧ (D.scope y).K = Finset.univ then
    Point.forecast (D.data h.choose) (D.scope h.choose) k h.choose_spec.2.1
      (D.policy h.choose) (z h.choose)
  else 0

theorem forecastAt_actual (A : Origin P Ω k) (p : Policy) (ω : Ω)
    (y : Y) (hy : D.slot y = s) (hk : (D.slot y).2.1 = k)
    (hs : (D.scope y).K = Finset.univ)
    (ha : HEq ((D.data y).point ω) (A.point ω)) (hp : D.policy y = p) :
    D.forecastAt s k (D.actual ω) = A.vector p ω := by
  have h : ∃ y, D.slot y = s ∧ (D.slot y).2.1 = k ∧ (D.scope y).K = Finset.univ :=
    ⟨y,hy,hk,hs⟩
  have he := D.slot.injective (h.choose_spec.1.trans hy.symm)
  rw [forecastAt,dif_pos h]
  apply Point.forecast_scan _ _ _ _ h.choose_spec.2.2
  · rw [he]
    exact ha
  · rw [he,hp]

end
end IntervalSums.Upper.NamedKey.PatternRoles.Watch
