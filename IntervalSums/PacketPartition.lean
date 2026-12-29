/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address weights on the children of a witnessed packet

A computation can continue when its tuple still has positive height
and its list has not reached the final depth. Each labeled child then
has the corresponding incoming role. Its weight is the restriction
of the parent group to that port's interval, including when the two
packet witnesses use different shifted words.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {v : Tuple P X δ H D W} {u : State n H D S B}

namespace Reserved
variable {k k' : Distance m} {h h' : ℕ} (r : Reserved k h)
    (hr : r.val.1.val < common k h r.val)

def next : Linked m :=
  ⟨(⟨r.val.1.val+1,Nat.succ_lt_succ (hr.trans_le (common_le _ _ _))⟩,r.val.2),
    Nat.succ_pos _⟩

@[simp] theorem parent_next : parent (r.next hr) = r.val := rfl

theorem next_active (hk : Agrees k' k h') (he : h = h'+1) :
    Active k' h' (r.next hr).val := by
  have hc : common k' h' (r.next hr).val = common k h r.val := by
    refine (common_parent hk (r.next hr)).symm.trans ?_
    rw [parent_next]
    exact congrArg (fun z => common k z r.val) he.symm
  unfold Active
  rw [hc]
  exact ⟨hr,r.property.2⟩

end Reserved

theorem labeled_child (hl : 0 < (src v).1.level.val) (hc : (kids v).Has u) : u.2 ≠ none := by
  obtain ⟨⟨⟨⟨s,a,b⟩,hr⟩,z,p,q⟩,he⟩ := v
  change Ordinary.Rule _ _ _ s a b at hr
  change Extra W s a b z p q at he
  change 0 < s.level.val at hl
  change (pair p q b).Has u at hc
  cases hr with
  | stop => contradiction
  | step _ _ _ h => exact (hl.ne' h).elim
  | left | right =>
    cases he
    cases hc
    exact fun h => by cases h
  | split =>
    cases he
    rcases hc with rfl | rfl <;> exact fun h => by cases h

theorem missing_side (hl : 0 < (src v).1.level.val)
    (b : Bool) (he : (grammar P X δ H D W).port v (Wire.side b) = none) :
    b = true ∧ portLo v (Wire.side b) = portHi v (Wire.side b) := by
  have h : kids v ≠ .leaf := by
    obtain ⟨⟨⟨⟨s,a,c⟩,hr⟩,z,p,q⟩,hx⟩ := v
    change Ordinary.Rule _ _ _ s a c at hr
    change 0 < s.level.val at hl
    change pair p q c ≠ .leaf
    cases hr with
    | stop h => exact (hl.ne' h).elim
    | step | left | right | split => exact fun hh => by cases hh
  cases b <;> cases ht : kids v <;>
    simp [Wire.side,System.port,grammar,ht,portLo,portHi,portMid] at he ⊢
  exact h ht

namespace Schedule
variable (d : Schedule P H D m B) (v : Tuple P X δ H D W) (j : Role m) [Fintype Z]

def sideTotal (b : Bool) : ℝ :=
  (d.group (src v) j).total (portLo v (Wire.side b)) (portHi v (Wire.side b))

theorem side_nonneg (b : Bool) : 0 ≤ d.sideTotal v j b :=
  PairAddress.total_nonneg _ _ _

theorem side_zero (b : Bool) :
    d.portGate v j (Wire.side b) = false ↔ d.sideTotal v j b = 0 := by
  rw [← Bool.not_eq_true,d.port_gate_iff,not_lt]
  exact ⟨fun h => le_antisymm h (d.side_nonneg v j b),fun h => h.le⟩

theorem side_missing (hl : 0 < (src v).1.level.val)
    (b : Bool) (he : (grammar P X δ H D W).port v (Wire.side b) = none) :
    d.sideTotal v j b = 0 :=
  PairAddress.total_empty _ _ _ (missing_side hl b he).2.ge

theorem side_support (hp : 0 < d.total (src v) j) :
    (d.portμ v j).Supports fun b => d.portGate v j (Wire.side b) = true := by
  intro i hi
  rw [d.port_gate_iff]
  have h := (d.group (src v) j).μ_support _ (portMid v) _ hp i hi
  change 0 < d.sideTotal v j ((d.portμ v j).draw i)
  change 0 < if (d.portμ v j).draw i then _ else _ at h
  cases hb : (d.portμ v j).draw i <;> rw [hb] at h <;> exact h

theorem zero_sideLaw (hz : d.total (src v) j = 0) : d.portμ v j = Law.pure false := by
  unfold portμ PairAddress.μ
  exact dif_neg (not_lt.mpr hz.le)

variable [DecidableEq (Tuple P X δ H D W)] (hv : Occurs v)
include hv

theorem side_partition :
    d.total (src v) j = d.sideTotal v j false + d.sideTotal v j true :=
  (d.group (src v) j).total_split _ _ _ hv.port_bounds.1 hv.port_bounds.2

theorem side_weighted (f : Bool → ℝ) :
    d.total (src v) j * (d.portμ v j).avg f =
      d.sideTotal v j false * f false + d.sideTotal v j true * f true :=
  (d.group (src v) j).μ_weighted _ _ _ hv.port_bounds.1 hv.port_bounds.2 f

theorem side_probability (b : Bool) :
    d.total (src v) j * (d.portμ v j).avg (fun a => if a = b then 1 else 0) =
      d.sideTotal v j b := by
  rw [d.side_weighted v j hv]
  cases b <;> simp

theorem probability_zero (hp : 0 < d.total (src v) j) (b : Bool) :
    (d.portμ v j).avg (fun a => if a = b then 1 else 0) = 0 ↔
      d.portGate v j (Wire.side b) = false := by
  rw [d.side_zero,← d.side_probability v j hv,mul_eq_zero,or_iff_right hp.ne']

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem forget_missing {U V D W : Type} (G : System U V)
    (t : Ports.Tuple V D W) (i : Port)
    (hi : (Ports.system G D W).port t i = none) : G.port t.1 i = none := by
  cases i <;> simp only [System.port,Ports.system] at hi ⊢ <;>
    cases hc : G.kids t.1 <;> simp [hc,Ports.attach] at hi ⊢

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W

abbrev Packet.schedule (a : saved) (w : Z → ℝ) :=
  localSchedule P V hε hε' μ hμ weighted hn w a.tuple a.context

abbrev Packet.total (a : saved) (w : Z → ℝ) := (a.schedule w).total (src a.tuple)

abbrev Packet.sideTotal (a : saved) (w : Z → ℝ) := (a.schedule w).sideTotal a.tuple

abbrev Packet.Roles (a : saved) :=
  Reserved (distances P V m a.tuple) (level P V a.tuple)

abbrev Packet.More (a : saved) (r : a.Roles) :=
  r.val.1.val < common (distances P V m a.tuple) (level P V a.tuple) r.val

abbrev Packet.sides (a : saved) (w : Z → ℝ) :=
  sideLaw P V hε hε' μ hμ weighted hn w a.tuple a.context

abbrev PacketTuple.port (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W) :=
  (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
    (saved)).port t

namespace PacketWitness
variable
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "childAt" => Decorated.src (Packet.tuple (kidP))

include ht

theorem packet_occurs : Occurs (topP).tuple :=
  picked_occurs P V k hε hε' ⟨x,ht.occurs⟩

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
    valueLaw P V hε hε' μ hμ weighted hn weight (topP).tuple (topP).context r b =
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

variable {z : Samples P V} {w : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (hw : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe z w)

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
end IntervalSums.TurnRead.Physical
