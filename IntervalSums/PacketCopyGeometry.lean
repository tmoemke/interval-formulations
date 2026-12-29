/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTransferSupport
public import IntervalSums.PacketLabelsLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared rank parameters for a copied record

A copied slot has the same height, pattern and grid on each side.
Both recorded addresses lie inside the respective physical ranges.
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

namespace PacketWitness

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

local notation "sched" => Packet.schedule (topP) weight
local notation "cpos" => Lengths.Chosen (Packet.resolution (topP) r) (Fin.val (Prod.fst (Subtype.val r)))
  (Fin.val (Prod.snd (Prod.snd (Subtype.val r))))


local notation "childR" => ht.childRole hu b he hl r hr

theorem child_parameters :
    (topP).resolution r = (kidP).resolution (childR) ∧
    height (level P V (topP).tuple) r.val =
      height (level P V (kidP).tuple) (childR).val := by
  obtain ⟨_,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
    (ht.join_port hu b he) (ht.child_labeled hu b he hl) (by cases b <;> intro h <;> cases h)
  change level P V (topP).tuple = level P V (kidP).tuple + 1 at hg
  have hc : common (distances P V m (topP).tuple) (level P V (topP).tuple) r.val =
      common (distances P V m (kidP).tuple) (level P V (kidP).tuple) (childR).val :=
    (congrArg (fun j => common (distances P V m (topP).tuple) j r.val) hg).trans
      (common_parent ha (r.next hr))
  refine ⟨congrArg (fun d => 2^d) hc,?_⟩
  exact (congrArg (fun h => PatternRoles.height h r.val) hg).trans (height_parent _ (r.next hr))

omit [Fintype Z] in
private theorem same_address {a a' d e : ℕ} {u : Target.Record Z a d} {v : Target.Record Z a' e}
    (hq : a = a') (hd : d = e) (he : HEq u v) : u.1 = v.1 := by
  subst a' e
  rw [eq_of_heq he]

local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)
local notation "scoreOf" => bandScore P V hε hε' μ hμ weighted hn weight α raw
local notation "packetT" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

set_option maxHeartbeats 550000 in
theorem copied_score (hs : (src (topP).tuple).2 ≠ none) (hp : (topP).total weight r.val ≠ 0)
    (i : cpos) (hb : (((topP).draw r).sel i).1 = b)
    {T X Y : Flow.Tree packetT} (hy : (TurnRead.base P V k).Accepted (T.map Prod.fst))
    (hx : X ∈ T.subtrees) (htop : X.top = t) (hx' : Y ∈ T.subtrees) (htop' : Y.top = u) :
    (kidP).readScore (childR)
        (scoreOf (kidP).location (childR) (curveOf (kidP).location (childR) Y))
        (((topP).draw r).sel i).2.val =
      scoreOf (topP).location r (curveOf (topP).location r X)
        (((topP).records r).source (.inl i)) := by
  obtain ⟨hq,hh⟩ := ht.child_parameters hu b he hl r hr
  obtain ⟨z,hz,hf⟩ := ht.copied_read hu b he hl r hr hp i hb
    (scoreOf (kidP).location (childR) (curveOf (kidP).location (childR) Y))
  rw [hf]
  symm
  have hc := ht.child_labeled hu b he hl
  have ht' : X.top.1 = (topP).tuple := (congrArg Prod.fst htop).trans ht.tuple
  have hu' : Y.top.1 = (kidP).tuple := (congrArg Prod.fst htop').trans hu.tuple
  refine eval_packetCurve_eq P V hε hε' μ hμ weighted hn weight α hk raw
    (topP).location r hy hx ht' hs (kidP).location (childR) hx' hu' hc hq rfl hh rfl
    _ z hz ?_ ?_
  · obtain ⟨a,ha,ha'⟩ := ht.source_address r hs hp (.inl i)
    unfold Target.pos
    rw [← ha']
    exact ha.2.2.2.2
  · obtain ⟨a,ha,ha'⟩ := ht.copied_address hu b he hl r hr hp i hb
    have hz' : some a = z.1 := ha'.trans (same_address hq rfl hz)
    unfold Target.pos
    rw [← hz']
    exact ha.2.2.2.2
end PacketWitness
end
end IntervalSums.TurnRead.Physical
