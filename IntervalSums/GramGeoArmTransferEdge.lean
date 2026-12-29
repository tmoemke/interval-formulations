/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmTransferEdge
public import IntervalSums.GramGeoDownTransferEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading the two arms on installed grammar edges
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

variable (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V μ hμ weighted hn α v' w').Transcript)
    (hz : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v w z).mass ω ≠ 0)
    (hz' : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v' w' z').mass ω ≠ 0)

include hz hz' in
theorem arm_edge (child : (kids v').Has (src v)) (seed : w.2 = w'.2)
    (y : {s // Placement.enabled w.1 s}) (hy : Cuts.beforeMeeting y.val) :
    let D := watch P V μ hμ weighted hn α v w
    let D' := watch P V μ hμ weighted hn α v' w'
    Placement.enabled w'.1 (Cuts.upSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 z = D'.forecastAt (Cuts.upSlot y.val) y.val.2.1 z' ∧
    D'.readAt D (Cuts.upSlot y.val) y z' = some (z y) := by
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
  exact Cuts.arm_all (fun x => legalNode P V m v x) (fun x => legalNode P V m v' x)
    (heights P V μ hμ weighted) hn r r' hr hr' w w' hw hw' seed α id
    ((src v).2.getD (Turns.memory k 0)) ((src v').2.getD (Turns.memory k 0)) h hu hx y hy

include hz in
theorem arm_meeting (y : {s // Placement.enabled w.1 s}) (hy : Cuts.atMeeting y.val) :
    let D := watch P V μ hμ weighted hn α v w
    Placement.enabled w.1 (Cuts.otherSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 z = D.forecastAt (Cuts.otherSlot y.val) y.val.2.1 z ∧
    D.readAt D (Cuts.otherSlot y.val) y z = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V μ hμ weighted hn α v w z ω).mp hz
  have hv := here_of_slot P V μ hμ weighted hn v w ω hw y
  obtain ⟨r,hr,_⟩ := legal_selected P V m v ω hv
  rw [ht]
  exact Cuts.meeting_all (fun x => legalNode P V m v x) (heights P V μ hμ weighted)
    hn r hr w hw α id ((src v).2.getD (Turns.memory k 0)) y hy

include hz in
theorem arm_switch (j : Fin (Full.cap m)) (side : Bool)
    (hy : Placement.enabled w.1 (Cuts.switchUpSlot j side)) :
    let D := watch P V μ hμ weighted hn α v w
    let y := (⟨Cuts.switchUpSlot j side,hy⟩ : {s // Placement.enabled w.1 s})
    Placement.enabled w.1 (Cuts.switchDownSlot j side) ∧
    D.forecastAt y.val j z = D.forecastAt (Cuts.switchDownSlot j side) j z ∧
    D.readAt D (Cuts.switchDownSlot j side) y z = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V μ hμ weighted hn α v w z ω).mp hz
  have hv := here_of_slot P V μ hμ weighted hn v w ω hw ⟨_,hy⟩
  obtain ⟨r,hr,_⟩ := legal_selected P V m v ω hv
  rw [ht]
  exact Cuts.switch_all (fun x => legalNode P V m v x) (heights P V μ hμ weighted)
    hn r hr w hw α id ((src v).2.getD (Turns.memory k 0)) j side hy

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
