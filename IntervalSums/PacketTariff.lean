/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketCopyGeometry
public import IntervalSums.RoleSuccessors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transporting an arbitrary address tariff

A tariff may inspect all target parameters and the address. It need
not be nonnegative. It is fixed as the physical interval subdivides,
so restriction to the child intervals preserves the full amount.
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

/-- Target height, argument pattern, resolution, band and address. -/
abbrev Tariff (Z : Type) := ℕ → Pattern → ℕ → ℕ → Z → ℝ

namespace Packet
variable (a : Packet P V hε hε' μ hμ weighted hn α raw W) (w : Z → ℝ)
    (F : Tariff Z) (r : a.Roles)

def price : Z → ℝ :=
  F (height (level P V a.tuple) r.val) r.val.2.1 (a.resolution r) r.val.2.2.val

def amount : ℝ :=
  ∑ z, ((a.schedule w).group (src a.tuple) r.val).entry (src a.tuple).1.lo.val
    ((src a.tuple).1.hi.val+1) z * a.price F r z

def entryAmount : ℝ :=
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ r.val.1.val = 0 then a.amount w F r else 0

def exitAmount : ℝ :=
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ ¬ (0 < level P V a.tuple ∧ a.More r)
    then a.amount w F r else 0

def receivedAmount : ℝ :=
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < r.val.1.val then a.amount w F r else 0

def sentAmount : ℝ :=
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < level P V a.tuple ∧ a.More r
    then a.amount w F r else 0

def partAmount (b : Bool) : ℝ :=
  ∑ z, ((a.schedule w).group (src a.tuple) r.val).entry
    (portLo a.tuple (Wire.side b)) (portHi a.tuple (Wire.side b)) z * a.price F r z

def sideAmount (b : Bool) : ℝ :=
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < level P V a.tuple ∧ a.More r
    then a.partAmount w F r b else 0

theorem amount_eq :
    a.amount w F r = a.total w r.val *
      ((a.schedule w).address (src a.tuple) r.val).avg (fun z => z.elim 0 (a.price F r)) :=
  (((a.schedule w).group (src a.tuple) r.val).weighted (src a.tuple).1.lo.val
    ((src a.tuple).1.hi.val+1) (fun z => z.elim 0 (a.price F r))).symm

theorem amount_zero (hz : a.total w r.val = 0) : a.amount w F r = 0 := by
  rw [amount_eq,hz,zero_mul]

theorem part_zero (b : Bool) (hz : a.sideTotal w r.val b = 0) : a.partAmount w F r b = 0 := by
  let d := (a.schedule w).group (src a.tuple) r.val
  let lo := portLo a.tuple (Wire.side b)
  let hi := portHi a.tuple (Wire.side b)
  have he : a.partAmount w F r b =
      d.total lo hi * (d.law lo hi).avg (fun z => z.elim 0 (a.price F r)) :=
    (d.weighted lo hi (fun z => z.elim 0 (a.price F r))).symm
  exact he.trans (mul_eq_zero_of_left hz _)

theorem amount_balance :
    0 = a.exitAmount w F - a.entryAmount w F + (a.sentAmount w F - a.receivedAmount w F) := by
  unfold exitAmount entryAmount sentAmount receivedAmount
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hh : (src a.tuple).2 ≠ none
  · simp only [and_iff_right hh]
    by_cases hg : 0 < level P V a.tuple ∧ a.More j
    · rw [if_neg (not_not.mpr hg),if_pos hg]
      rcases Nat.eq_zero_or_pos j.val.1.val with hd|hd
      · simp [hd]
      · simp [hd.ne',hd]
    · rw [if_pos hg,if_neg hg]
      rcases Nat.eq_zero_or_pos j.val.1.val with hd|hd
      · simp [hd]
      · simp [hd.ne',hd]
  · simp [hh]

theorem received_top (hr : level P V a.tuple = V.H + 1) : a.receivedAmount w F = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  split
  · apply amount_zero
    apply Finset.sum_eq_zero
    intro z _
    unfold PairAddress.entry
    apply if_neg
    intro h
    have hu : RankData.level P (a.schedule w).levels z ≤ V.H :=
      (a.schedule w).levels.height_le _
    have he : RankData.level P (a.schedule w).levels z =
        level P V a.tuple + r.val.1.val := h.1.1
    omega
  · rfl

end Packet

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

variable (F : Tariff Z)
include ht

theorem amount_split :
    (topP).amount weight F r =
      (topP).partAmount weight F r false + (topP).partAmount weight F r true := by
  unfold Packet.amount Packet.partAmount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← add_mul]
  exact congrArg (· * _) (((sched).group (src (topP).tuple) r.val).entry_split _ _ _
    ht.packet_occurs.port_bounds.1 ht.packet_occurs.port_bounds.2 z)

theorem amount_sides :
    (topP).sentAmount weight F =
      (topP).sideAmount weight F false + (topP).sideAmount weight F true := by
  unfold Packet.sentAmount Packet.sideAmount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · exact ht.amount_split r F
  · exact (add_zero _).symm

theorem amount_missing (hm : t.port (Wire.side b) = none) :
    (topP).sideAmount weight F b = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  split
  · rename_i h
    exact (topP).part_zero weight F r b (ht.missing_weight b h.2.1 r hm)
  · rfl

include hu he

theorem child_price : (topP).price F r = (kidP).price F (childR) := by
  obtain ⟨hq,hh⟩ := ht.child_parameters hu b he hl r hr
  unfold Packet.price
  rw [hh,hq]
  rfl

theorem child_amount :
    (topP).partAmount weight F r b = (kidP).amount weight F (childR) := by
  have hc := ht.child_labeled hu b he hl
  obtain ⟨h₁,h₂⟩ := port_interval _ _ (ht.join_port hu b he) hc
  have hg := (ht.join_certified hu b he hc (r.next hr)).1
  rw [Reserved.parent_next] at hg
  unfold Packet.partAmount Packet.amount Packet.schedule
  rw [h₁,h₂,hg,ht.child_price hu b he hl r hr F]
  rfl

theorem side_amount :
    (topP).sideAmount weight F b = (kidP).receivedAmount weight F := by
  by_cases hs : (src (kidP).tuple).2 ≠ none
  · obtain ⟨htop,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
      (ht.join_port hu b he) hs (by cases b <;> intro h <;> cases h)
    change level P V (topP).tuple = level P V (kidP).tuple + 1 at hg
    change Agrees (distances P V m (kidP).tuple) (distances P V m (topP).tuple)
      (level P V (kidP).tuple) at ha
    have hl : 0 < level P V (topP).tuple := by rw [hg]; exact Nat.succ_pos _
    unfold Packet.sideAmount Packet.receivedAmount
    simp only [and_iff_right hs,and_iff_right htop,and_iff_right hl]
    refine Eq.trans ?_ (Reserved.sum_successors ha hg ((kidP).amount weight F)).symm
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (topP).More r
    · rw [if_pos hr,dif_pos hr]
      exact ht.child_amount hu b he hl r hr F
    · rw [if_neg hr,dif_neg hr]
  · have hl : ¬ 0 < level P V (topP).tuple := fun h => hs (ht.child_labeled hu b he h)
    simp [Packet.sideAmount,Packet.receivedAmount,hs,hl]

end PacketWitness
end
end IntervalSums.TurnRead.Physical
