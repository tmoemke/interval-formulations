/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketZero
public import IntervalSums.PacketTariffTree
public import IntervalSums.PacketLabelsExit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact payment of the zero-source term at a stop

A stop has no low target bits left to read. Every cut in the current
interval thus has the target label specified by the stored suffix.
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

def Packet.stopBase (a : saved) (w : Z → ℝ) : Tariff Z := fun h p q l z =>
  if l = 0 then PairAddress.signed w
    (fun u => Target.payoff P (Scale.levels P V) p q u
      (Target.offset q (h - level P V a.tuple)
        ((src a.tuple).2.getD (Turns.memory k 0))) 0 0 - (P.addr u).score.eval 1 1) (some z)
  else 0

def Packet.localBase (a : saved) (w : Z → ℝ) := a.exitAmount w (a.stopBase w)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "addr" => (pkt).location
local notation "topOn" => (src (pkt).tuple).2 ≠ none
local notation "goOn" => 0 < level P V (pkt).tuple ∧ (pkt).More r
set_option quotPrecheck true

include H hx

theorem stopped_label (hl : topOn) (hs : ¬(goOn)) (j : Fin (n+1))
    (ha : (src (pkt).tuple).1.lo.val ≤ j.val ∧ j.val < (src (pkt).tuple).1.hi.val + 1) :
    Target.bucket ((pkt).resolution r) (height (level P V (pkt).tuple) r.val) (H.ranks.r j) =
      Target.offset ((pkt).resolution r) r.val.1.val
        ((src (pkt).tuple).2.getD (Turns.memory k 0)) := by
  obtain ⟨_,hw⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  have he : (x.map Prod.fst).top = (pkt).tuple := (Flow.Tree.map_top _ _).trans hw.tuple
  have hx' := Flow.Tree.map_mem_subtrees Prod.fst hx
  have hc := canonical_mem_subtrees H.projected H.ranks_eq hx' (by rwa [he])
  dsimp only at hc
  rw [he] at hc
  have hk' : r.val.1.val ≤ k :=
    r.property.1.trans ((common_le _ _ _).trans ((Nat.le_add_right _ _).trans hk))
  have hm : 0 < (pkt).resolution r / 2^r.val.1.val :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have hcurve := Target.treeCurve_at hc hm j ha
  have hzero := packetCurve_last (pkt) r hw.tuple hs
  unfold packetCurve subtreeCurve at hzero
  rw [he] at hzero
  rw [hzero] at hcurve
  have hi := (hc.fibre j).mpr ha
  change H.ranks.r j / 2^(src (pkt).tuple).1.level.val =
    H.ranks.r (src (pkt).tuple).1.lo / 2^(src (pkt).tuple).1.level.val at hi
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hl
  have hmem := occupied_memory H.projected (Flow.Tree.count_top_of_mem_subtrees hx')
    (b := b) (by rwa [he])
  rw [he] at hmem
  unfold PatternRoles.height level
  rw [Target.bucket_split (Nat.pow_dvd_pow _ r.property.1) hk',← hcurve,hi,hb,Option.getD_some,hmem]
  rfl

theorem localBase_eq :
    (pkt).localBase weight = (pkt).exitAmount weight (baseTariff P V weight H.ranks) := by
  unfold Packet.localBase Packet.exitAmount
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    unfold Packet.amount
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold PairAddress.entry
    split
    · rename_i ha
      have hb := H.stopped_label hx j h.1 h.2 (P.addr z).cut ha.2
      unfold Packet.price Packet.stopBase baseTariff
      simp only [PairAddress.signed,PatternRoles.height,Nat.add_sub_cancel_left,show
        Target.bucket ((pkt).resolution j) (level P V (pkt).tuple + j.val.1.val)
          (H.ranks.r (P.addr z).cut) = _ from hb]
    · rw [zero_mul,zero_mul]
  · rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
