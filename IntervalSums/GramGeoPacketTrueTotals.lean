/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueTotals
public import IntervalSums.GramGeoPacketTrueFlow
public import IntervalSums.GramGeoPacketTrueAverage
public import IntervalSums.GramPayoffScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The population price of a truthful derivation
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)

local notation "curveOf" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T x : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (ω : Legal (TurnRead.base P V k)) (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
set_option quotPrecheck true

variable (hw : ∀ t, 0 < T.count t →
      PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω t)

include hx hw in
theorem true_start (hl : (src (pkt).tuple).2 ≠ none) (hr : r.val.1.val = 0)
    (f : (pkt).Mark r → ℝ) :
    (pkt).population weight r f = (pkt).truePay weight ω r f := by
  have ht := hw _ (Flow.Tree.count_top_of_mem_subtrees hx)
  by_cases hp : (pkt).total weight r.val = 0
  · rw [Packet.population,Packet.truePay,hp,zero_mul,zero_mul]
  have hv := (((pkt).schedule weight).live_iff (src (pkt).tuple) r.val).mpr
    ⟨r.property,hl,lt_of_le_of_ne (PairAddress.total_nonneg _ _ _) (Ne.symm hp)⟩
  have he := reservedCode_start P V μ hμ weighted hn (pkt).tuple (pkt).context ω
    hk weight α (pkt).transcript ht.truthful_present r hv hr
  unfold Packet.truePay Packet.truthfulCode
  rw [he]
  rfl

include hx hw in
theorem true_entry :
    startScore weight x = (pkt).entryAmount weight ((pkt).trueTariff weight ω H.ranks) := by
  unfold startScore Packet.entryAmount
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [true_start hx ω j hw h.1 h.2]
    exact H.true_pay hx ω j h.1
  · rfl

include hx in
theorem true_exit :
    trueExit ω weight x.top = (pkt).exitAmount weight ((pkt).trueTariff weight ω H.ranks) := by
  obtain ⟨_,ht⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  unfold trueExit Packet.exitAmount
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [← packetCurve_last (pkt) j ht.tuple h.2]
    exact H.true_pay hx ω j h.1
  · rfl

include H hw in
theorem true_total :
    T.total (trueExit ω weight) = sampledDifference weight T := by
  rw [← H.entry_eq,← Flow.Tree.accumulate_top (trueExit ω weight)]
  exact (Flow.Tree.accumulate_eq_total T _ _ (fun _ hx => H.true_exit hx ω)).trans
    ((H.truthful_balance ω hw).symm.trans
      (Flow.Tree.accumulate_eq_total T _ _ (fun _ hx => H.true_entry hx ω hw)).symm)

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
