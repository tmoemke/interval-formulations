/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueFlow
public import IntervalSums.PacketTrueAverage
public import IntervalSums.PacketScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The population price of a truthful derivation

At a start the two codes are exactly the local forecast. At a stop
the local continuation already gives the final target bucket.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)


local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)


namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (ω : Samples P V) (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
set_option quotPrecheck true

variable (hw : ∀ t, 0 < T.count t →
      PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe ω t)

include hx hw in
theorem true_start (hl : (src (pkt).tuple).2 ≠ none) (hr : r.val.1.val = 0)
    (f : (pkt).Mark r → ℝ) :
    (pkt).population weight r f = (pkt).truePay weight ω r f := by
  have ht := hw _ (Flow.Tree.count_top_of_mem_subtrees hx)
  by_cases hp : (pkt).total weight r.val = 0
  · rw [Packet.population,Packet.truePay,hp,zero_mul,zero_mul]
  have hv := (((pkt).schedule weight).live_iff (src (pkt).tuple) r.val).mpr
    ⟨r.property,hl,lt_of_le_of_ne (PairAddress.total_nonneg _ _ _) (Ne.symm hp)⟩
  have he := reservedCode_start P V hε hε' μ hμ weighted hn (pkt).tuple (pkt).context ω
    hk weight α raw (pkt).transcript ht.truthful_present r hv hr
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
end IntervalSums.TurnRead.Physical
