/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownPresenceEdge
public import IntervalSums.GramGeoDownTransferEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The inherited part of a child context
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : Legal (TurnRead.base P V k))

theorem down_presence (hv : labelled P V v ω)
    (hc' : 0 < ω.val.count v') (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V v' μ hμ weighted hn m).choose M ω) :
    Cuts.DownPresence (placement P V v μ hμ weighted hn m) w
      (placement P V v' μ hμ weighted hn m) w' := by
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ω.property.2 hc' child).1 hv.2
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m v' ω ⟨hc',hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  let d := heights P V μ hμ weighted
  let f := fun x => legalNode P V m v x
  let g := fun x => legalNode P V m v' x
  exact ⟨Cuts.down_child_iff f g d hn r r' hr hr' w w' hw hw' h hu hx,
    Cuts.down_parent_iff f g d hn r r' hr hr' w w' hw hw' h hu hx,
    Cuts.down_cells_eq f g d hn r r' hr hr' w w' hw hw' h hu hx⟩

/-- Two samples use the same parent and header, but may have different
child tuples and headers. Only the common child state has to be labelled. -/
theorem down_agree (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v))
    (hc : 0 < ω.val.count v)
    (hp : 0 < ω.val.count v')
    (ht : 0 < ((fun ω : Legal (TurnRead.base P V k) => ω.val) ω').count t)
    (hp' : 0 < ((fun ω : Legal (TurnRead.base P V k) => ω.val) ω').count v')
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (ha : a.1 = (placement P V t μ hμ weighted hn m).choose M ω')
    (hw' : w'.1 = (placement P V v' μ hμ weighted hn m).choose M ω)
    (ha' : w'.1 = (placement P V v' μ hμ weighted hn m).choose M ω') :
    Cuts.DownAgree (placement P V v μ hμ weighted hn m) w
      (placement P V t μ hμ weighted hn m) a := by
  have h := down_presence P V μ hμ weighted hn v v' w w' ω ⟨hc,label⟩ hp child hw hw'
  exact h.agree (down_presence P V μ hμ weighted hn t v' a w' ω'
    ⟨ht,by rw [hs]; exact label⟩ hp' (by rw [hs]; exact child) ha ha')

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
