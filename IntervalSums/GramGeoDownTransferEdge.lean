/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildEdges
public import IntervalSums.DownTransferEdge
public import IntervalSums.GramBuildPort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending verifications on a grammar edge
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
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (v v' : Choice P V k) (w w' : Key n m M)
    (ω : Legal (TurnRead.base P V k))

theorem here_of_slot
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (y : {s // Placement.enabled w.1 s}) :
    labelled P V v ω := by
  have he := ((Placement.enabled_iff w.1 (placement P V v μ hμ weighted hn m)
    ω hw y.val).mp y.property).2
  change (Cuts.entries (fun x => legalNode P V m v x) ω y.val.1
    (Route.source y.val.2)).isSome at he
  by_contra hv
  rw [Cuts.entries,absent P V v ω m hv] at he
  contradiction

variable (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V μ hμ weighted hn α v' w').Transcript)
    (hz : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v w z).mass ω ≠ 0)
    (hz' : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v' w' z').mass ω ≠ 0)

include hz hz' in
theorem down_edge (child : (kids v').Has (src v)) (seed : w.2 = w'.2)
    (y : {s // Placement.enabled w.1 s}) (hy : 0 < ((Route.level y.val.2).getD 0).val) :
    let D := watch P V μ hμ weighted hn α v w
    let D' := watch P V μ hμ weighted hn α v' w'
    D'.readAt D (Cuts.downParentSlot y.val) y z' = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V μ hμ weighted hn α v w z ω).mp hz
  obtain ⟨⟨hc',hw'⟩,ht'⟩ := (present_iff P V μ hμ weighted hn α v' w' z' ω).mp hz'
  have hv := here_of_slot P V μ hμ weighted hn v w ω hw y
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ω.property.2 hc' child).1 hv.2
  have hv' : labelled P V v' ω := ⟨hc',hl'⟩
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m v' ω hv'
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  rw [ht,ht']
  exact Cuts.down_all (fun x => legalNode P V m v x) (fun x => legalNode P V m v' x)
    (heights P V μ hμ weighted) hn r r' hr hr' w w' hw hw' seed α h hu hx
    ((src v).2.getD (Turns.memory k 0)) ((src v').2.getD (Turns.memory k 0))
    (by rw [legal_memory P V v ω hv r hX]; rfl)
    (by rw [legal_memory P V v' ω hv' r' hX']; rfl) y hy

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
