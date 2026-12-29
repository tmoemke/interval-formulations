/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTruePrice
public import IntervalSums.GramPayoffTariffTree
public import IntervalSums.GramPayoffPopulation
public import IntervalSums.GramGeoPacketTruthful

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prices for every address of a truthful packet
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

namespace Packet
variable (a : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (w : Z → ℝ) (ω : Legal (TurnRead.base P V k)) (R : RankData n V.H) (r : a.Roles)

abbrev truthfulCode :=
  reservedCode P V μ hμ weighted hn α a.tuple a.context r ω

def truePay (f : a.Mark r → ℝ) :=
  a.total w r.val *
    (((a.schedule w).address (src a.tuple) r.val).map (a.truthfulCode ω r)).avg f

def truePrice (z : Z) :=
  Target.band P (Scale.levels P V) w r.val.2.1
    (Target.bucket (a.resolution r) (height (level P V a.tuple) r.val) (R.r (P.addr z).cut))
    (a.truthfulCode ω r (some z))

/-- The height, pattern and band identify a role within a fixed packet. -/
def trueTariff : Tariff Z := fun h p _ l =>
  if he : ∃ j : a.Roles, height (level P V a.tuple) j.val = h ∧ j.val.2.1 = p ∧
      j.val.2.2.val = l then
    a.truePrice w ω R he.choose
  else fun _ => 0

omit [Fintype Z] in
theorem true_price :
    a.price (a.trueTariff w ω R) r = a.truePrice w ω R r := by
  unfold price trueTariff
  have he : ∃ j : a.Roles, height (level P V a.tuple) j.val =
      height (level P V a.tuple) r.val ∧ j.val.2.1 = r.val.2.1 ∧
      j.val.2.2.val = r.val.2.2.val := ⟨r,rfl,rfl,rfl⟩
  rw [dif_pos he]
  exact congrArg (a.truePrice w ω R) (Subtype.ext
    (Prod.ext (Fin.ext (Nat.add_left_cancel he.choose_spec.1))
      (Prod.ext he.choose_spec.2.1 (Fin.ext he.choose_spec.2.2))))

end Packet

namespace VerifierTree
variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T x : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (ω : Legal (TurnRead.base P V k)) (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
set_option quotPrecheck true

include hx in
theorem true_pay (hl : (src (pkt).tuple).2 ≠ none) :
    (pkt).truePay weight ω r (paymentScore weight curveOf x r) =
      (pkt).amount weight ((pkt).trueTariff weight ω H.ranks) r := by
  obtain ⟨_,hw⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  unfold Packet.truePay Packet.amount
  rw [Law.map_avg,Packet.true_price]
  unfold Packet.total Schedule.total Schedule.address
  rw [PairAddress.weighted]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold PairAddress.entry
  split
  · rename_i h
    exact congrArg (_ * ·) (eval_packetCurve P V μ hμ weighted hn weight α hk
      (pkt).location r H.projected hx hw.tuple hl ((pkt).truthfulCode ω r (some z))
      ⟨h.2.1,Nat.le_of_lt_succ h.2.2⟩)
  · rw [zero_mul,zero_mul]

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
