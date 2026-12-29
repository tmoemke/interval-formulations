/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueEdge
public import IntervalSums.GramGeoPacketTruePrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conservation of the truthful prices along a live edge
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

namespace PacketWitness

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

local notation "sched" => Packet.schedule (topP) weight
local notation "cpos" => Lengths.Chosen (Packet.resolution (topP) r) (Fin.val (Prod.fst (Subtype.val r)))
  (Fin.val (Prod.snd (Prod.snd (Subtype.val r))))

local notation "childR" => ht.childRole hu b he hl r hr

local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
include ht

theorem truthful_present :
    ((cat).atKey trees (topP).tuple (topP).seed (topP).key).mass x ≠ 0 := by
  rw [ht.key]
  exact at_pick P V μ hμ weighted hn α (topP).seed x _ ht.occurs

theorem truthful_context :
    (topP).context.1 = (placement P V (topP).tuple μ hμ weighted hn m).choose M x :=
  ((present_iff P V μ hμ weighted hn α (topP).tuple (topP).context
    (topP).transcript x).mp ht.truthful_present).1.2

include hu he

theorem code_child (hs : (src (topP).tuple).2 ≠ none)
    (hp : (kidP).total weight (childR).val ≠ 0) :
    HEq ((topP).truthfulCode x r) ((kidP).truthfulCode x (childR)) := by
  have hc := ht.child_labeled hu b he hl
  have hv := (((kidP).schedule weight).live_iff (src (kidP).tuple) (childR).val).mpr
    ⟨(childR).property,hc,lt_of_le_of_ne (PairAddress.total_nonneg _ _ _) hp.symm⟩
  exact reservedCode_edge P V μ hμ weighted hn (kidP).tuple (topP).tuple
    (kidP).context (topP).context x ⟨hu.occurs,hc⟩ ⟨ht.occurs,hs⟩ (ht.join_child hu b he)
    hu.truthful_context ht.truthful_context hk weight α (ht.join_seed hu b he).symm
    (r.next hr) hv r.property

omit ht hu he [Fintype Z] in
private theorem prices_eq {q q' l l' h h' : ℕ} (p : Pattern) (w : Z → ℝ)
    (R : RankData n V.H) (z : Z)
    {c : Option Z → Target.Record Z q l} {c' : Option Z → Target.Record Z q' l'}
    (hq : q = q') (hl : l = l') (hh : h = h') (heq : HEq c c') :
    Target.band P (Scale.levels P V) w p
      (Target.bucket q h (R.r (P.addr z).cut)) (c (some z)) =
    Target.band P (Scale.levels P V) w p
      (Target.bucket q' h' (R.r (P.addr z).cut)) (c' (some z)) := by
  subst q' l' h'
  rw [eq_of_heq heq]

variable (R : RankData n V.H)
set_option quotPrecheck false
local notation "F₀" => (topP).trueTariff weight x R
local notation "F₁" => (kidP).trueTariff weight x R
set_option quotPrecheck true

theorem truthful_amount (hs : (src (topP).tuple).2 ≠ none) :
    (topP).partAmount weight F₀ r b = (kidP).amount weight F₁ (childR) := by
  rw [ht.child_amount hu b he hl r hr]
  by_cases hp : (kidP).total weight (childR).val = 0
  · rw [Packet.amount_zero _ _ _ _ hp,Packet.amount_zero _ _ _ _ hp]
  have hc := ht.code_child hu b he hl r hr hs hp
  obtain ⟨hq,hh⟩ := ht.child_parameters hu b he hl r hr
  unfold Packet.amount
  rw [← ht.child_price hu b he hl r hr,Packet.true_price,Packet.true_price]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (_ * ·) (prices_eq (P := P) (V := V) r.val.2.1 weight R z hq
    (show r.val.2.2.val = (childR).val.2.2.val from rfl) hh hc)

end PacketWitness
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
