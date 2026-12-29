/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPartition
public import IntervalSums.GramBuildPacketGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address weights on the children of a witnessed packet
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private theorem forget_missing {U V D W : Type} (G : System U V)
    (t : Ports.Tuple V D W) (i : Port)
    (hi : (Ports.system G D W).port t i = none) : G.port t.1 i = none := by
  cases i <;> simp only [System.port,Ports.system] at hi ⊢ <;>
    cases hc : G.kids t.1 <;> simp [hc,Ports.attach] at hi ⊢

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

abbrev Packet.schedule (a : saved) (w : Z → ℝ) :=
  localSchedule P V μ hμ weighted hn w a.tuple a.context

abbrev Packet.total (a : saved) (w : Z → ℝ) := (a.schedule w).total (src a.tuple)

abbrev Packet.sideTotal (a : saved) (w : Z → ℝ) := (a.schedule w).sideTotal a.tuple

abbrev Packet.Roles (a : saved) :=
  Reserved (distances P V m a.tuple) (level P V a.tuple)

abbrev Packet.More (a : saved) (r : a.Roles) :=
  r.val.1.val < common (distances P V m a.tuple) (level P V a.tuple) r.val

abbrev Packet.sides (a : saved) (w : Z → ℝ) :=
  sideLaw P V μ hμ weighted hn w a.tuple a.context

abbrev PacketTuple.port (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) :=
  (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
    (saved)).port t

namespace PacketWitness
variable
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x y : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "childAt" => Decorated.src (Packet.tuple (kidP))

include ht

theorem packet_occurs : Occurs (topP).tuple :=
  picked_occurs P V k ⟨x,ht.occurs⟩

theorem side_sum :
    (topP).total weight r.val =
      (topP).sideTotal weight r.val false + (topP).sideTotal weight r.val true :=
  ((topP).schedule weight).side_partition _ _ ht.packet_occurs

theorem side_average (f : Bool → ℝ) :
    (topP).total weight r.val * ((topP).sides weight r).avg f =
      (topP).sideTotal weight r.val false * f false +
        (topP).sideTotal weight r.val true * f true :=
  ((topP).schedule weight).side_weighted _ _ ht.packet_occurs f

theorem side_probability :
    (topP).total weight r.val * ((topP).sides weight r).avg (fun a => if a = b then 1 else 0) =
      (topP).sideTotal weight r.val b :=
  ((topP).schedule weight).side_probability _ _ ht.packet_occurs b

include hl

theorem missing_weight (hm : t.port (Wire.side b) = none) :
    (topP).sideTotal weight r.val b = 0 := by
  have hh := forget_missing (TurnRead.base P V k) t (Wire.side b) hm
  rw [ht.tuple] at hh
  exact ((topP).schedule weight).side_missing _ _ hl b hh

include hu he

theorem child_labeled : (childAt).2 ≠ none :=
  labeled_child hl (ht.join_child hu b he)

theorem child_active : Active (distances P V m (kidP).tuple) (level P V (kidP).tuple)
    (r.next hr).val := by
  obtain ⟨_,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
    (ht.join_port hu b he) (ht.child_labeled hu b he hl) (by cases b <;> intro h <;> cases h)
  exact r.next_active hr ha hg

def incoming_child : IncomingAt m id childAt :=
  ⟨r.next hr,ht.child_labeled hu b he hl,ht.child_active hu b he hl r hr⟩

theorem restricted_child :
    (topP).sideTotal weight r.val b = (kidP).total weight (r.next hr).val := by
  have h := ht.child_labeled hu b he hl
  obtain ⟨h₁,h₂⟩ := port_interval _ _ (ht.join_port hu b he) h
  have hg := (ht.join_certified hu b he h (r.next hr)).1
  rw [Reserved.parent_next] at hg
  unfold Packet.sideTotal Packet.total Packet.schedule Schedule.sideTotal Schedule.total
  rw [h₁,h₂,hg]

theorem child_probability :
    (topP).total weight r.val * ((topP).sides weight r).avg (fun a => if a = b then 1 else 0) =
      (kidP).total weight (r.next hr).val :=
  (ht.side_probability b r).trans (ht.restricted_child hu b he hl r hr)

theorem gate_child :
    ((topP).schedule weight).portGate (topP).tuple r.val (Wire.side b) = true ↔
      ((kidP).schedule weight).live childAt (r.next hr).val := by
  have hg := (ht.join_certified hu b he (ht.child_labeled hu b he hl) (r.next hr)).1
  rw [Reserved.parent_next] at hg
  exact ((topP).schedule weight).port_gate_live _ _ _ (ht.join_port hu b he)
    (ht.child_labeled hu b he hl) (ht.child_active hu b he hl r hr) hg

theorem child_zero :
    (kidP).total weight (r.next hr).val = 0 ↔
      ((topP).schedule weight).portGate (topP).tuple r.val (Wire.side b) = false := by
  rw [← ht.restricted_child hu b he hl r hr]
  exact (((topP).schedule weight).side_zero _ _ _).symm

theorem child_law :
    valueLaw P V μ hμ weighted hn weight (topP).tuple (topP).context r b =
      ((kidP).schedule weight).address childAt (r.next hr).val := by
  have hc := ht.child_labeled hu b he hl
  have ha := ht.join_address hu b he hc (r.next hr)
  rw [Reserved.parent_next] at ha
  exact (((topP).schedule weight).port_outgoing _ r.val b (ht.join_port hu b he) hc).trans ha

omit hu he

theorem missing_probability (hm : t.port (Wire.side b) = none)
    (hp : 0 < (topP).total weight r.val) :
    ((topP).sides weight r).avg (fun a => if a = b then 1 else 0) = 0 := by
  apply mul_left_cancel₀ hp.ne'
  rw [ht.side_probability b r,ht.missing_weight b hl r hm,mul_zero]

variable {z : Legal (TurnRead.base P V k)} {w : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (hw : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe z w)

local notation "rightP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd w)))

include hu

theorem partition_unary
    (left : t.port .left = u.port .source) (right : t.port .right = none) :
    (topP).total weight r.val = (kidP).total weight (r.next hr).val := by
  rw [ht.side_sum r,ht.missing_weight true hl r right,add_zero]
  exact ht.restricted_child hu false left hl r hr

theorem weighted_unary
    (left : t.port .left = u.port .source) (right : t.port .right = none) (f : Bool → ℝ) :
    (topP).total weight r.val * ((topP).sides weight r).avg f =
      (kidP).total weight (r.next hr).val * f false := by
  rw [ht.side_average r f,ht.missing_weight true hl r right,zero_mul,add_zero,
    ht.restricted_child hu false left hl r hr]

include hw

theorem partition_split
    (left : t.port .left = u.port .source) (right : t.port .right = w.port .source) :
    (topP).total weight r.val =
      (kidP).total weight (r.next hr).val + (rightP).total weight (r.next hr).val := by
  rw [ht.side_sum r,ht.restricted_child hu false left hl r hr,
    ht.restricted_child hw true right hl r hr]

theorem weighted_split
    (left : t.port .left = u.port .source) (right : t.port .right = w.port .source)
    (f : Bool → ℝ) :
    (topP).total weight r.val * ((topP).sides weight r).avg f =
      (kidP).total weight (r.next hr).val * f false +
        (rightP).total weight (r.next hr).val * f true := by
  rw [ht.side_average r f,ht.restricted_child hu false left hl r hr,
    ht.restricted_child hw true right hl r hr]

end PacketWitness
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
