/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleSuccessors
public import IntervalSums.GramPayoffOwn
public import IntervalSums.GramPayoffTransferSupport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Paying from a child subtree alone
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

local notation "paymentsAt" => Payments (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W)
local notation "scoreAt" => bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α

def paymentChild {X : Type} : Branch X → Bool → Option X
  | .leaf, _ => none
  | .unary x, false => some x
  | .unary _, true => none
  | .split x _, false => some x
  | .split _ y, true => some y

variable (weight)
    (C : Curves (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W))

abbrev paymentScore (x : Flow.Tree fullTuple) (r : x.top.2.2.2.2.Roles) :=
  scoreAt x.top.2.2.2.2.location r (C x.top.2.2.2.2.location r x)

def readChild (x : Flow.Tree fullTuple) (r : Role m) (i : ℕ) :=
  let a := x.top.2.2.2.2
  let k := distances P V m a.tuple
  let h := level P V a.tuple
  if e : ∃ j : ReservedIncoming k h, parent j.val = r then
    let s := reservedSource k h e.choose
    a.readScore s (paymentScore weight C x s) i
  else 0

def payChildren : paymentsAt := fun _ _ r d i =>
  match paymentChild d i.1 with
  | none => 0
  | some x => readChild weight C x r.val i.2.val

def sending (x : Flow.Tree fullTuple) :=
  let a := x.top.2.2.2.2
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < level P V a.tuple ∧ a.More r then
    a.sidePay weight r
      (payChildren weight C a.location (x.top.2.2.1,x.top.2.2.2.1) r x.branches)
  else 0

def receiving (x : Flow.Tree fullTuple) :=
  let a := x.top.2.2.2.2
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < r.val.1.val then
    a.sourcePay weight r (paymentScore weight C x r)
  else 0

omit [Fintype Z] in
theorem readChild_eq (x : Flow.Tree fullTuple) (s : x.top.2.2.2.2.Roles)
    (hs : 0 < s.val.1.val) (i : ℕ) :
    readChild weight C x (parent ⟨s.val,hs⟩) i =
      x.top.2.2.2.2.readScore s (paymentScore weight C x s) i := by
  let a := x.top.2.2.2.2
  let k := distances P V m a.tuple
  let h := level P V a.tuple
  have e : ∃ j : ReservedIncoming k h, parent j.val = parent ⟨s.val,hs⟩ :=
    ⟨⟨⟨s.val,hs⟩,s.property⟩,rfl⟩
  have he : reservedSource k h e.choose = s :=
    Subtype.ext (congrArg (fun z : Linked m => z.val) (parent_injective e.choose_spec))
  unfold readChild
  dsimp only
  rw [dif_pos e]
  exact congrArg (fun r : a.Roles => a.readScore r (paymentScore weight C x r) i) he

def sendSide (x : Flow.Tree fullTuple) (b : Bool) :=
  let a := x.top.2.2.2.2
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ 0 < level P V a.tuple ∧ a.More r then
    a.sideTotal weight r.val b * (Law.uniform (a.Children r b)).avg fun i =>
      payChildren weight C a.location (x.top.2.2.1,x.top.2.2.2.1) r x.branches ⟨b,i⟩
  else 0

namespace PacketWitness
variable {weight C}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {ω ω' : Legal (TurnRead.base P V k)}
    {x y : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω x.top)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω' y.top)
    (b : Bool) (he : x.top.port (Wire.side b) = y.top.port .source)
    (hl : 0 < level P V x.top.2.2.2.2.tuple)
    (r : x.top.2.2.2.2.Roles) (hr : x.top.2.2.2.2.More r)
    (C : Curves (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W))

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
local notation "childR" => ht.childRole hu b he hl r hr
local notation "slotsAt" => payChildren weight C (pkt).location (x.top.2.2.1,x.top.2.2.2.1) r x.branches
set_option quotPrecheck true

theorem pay_read (hc : paymentChild x.branches b = some y) (i : (pkt).Children r b) :
    slotsAt ⟨b,i⟩ = (kid).readScore (childR) (paymentScore weight C y (childR)) i.val := by
  unfold payChildren
  simp only [hc]
  exact readChild_eq weight C y (childR) (r.next hr).property i.val

include ht

theorem sending_sides :
    sending weight C x = sendSide weight C x false + sendSide weight C x true := by
  unfold sending sendSide
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · exact ht.side_average r _
  · exact (add_zero _).symm

theorem side_missing (hm : x.top.port (Wire.side b) = none) :
    sendSide weight C x b = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split
  · rename_i h
    rw [ht.missing_weight b h.2.1 r hm,zero_mul]
  · rfl

include hu he

theorem side_received (hc : paymentChild x.branches b = some y) :
    sendSide weight C x b = receiving weight C y := by
  by_cases hs : (src (kid).tuple).2 ≠ none
  · obtain ⟨htop,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
      (ht.join_port hu b he) hs (by cases b <;> intro h <;> cases h)
    change level P V (pkt).tuple = level P V (kid).tuple + 1 at hg
    change Agrees (distances P V m (kid).tuple) (distances P V m (pkt).tuple) (level P V (kid).tuple) at ha
    have hl : 0 < level P V (pkt).tuple := by rw [hg]; exact Nat.succ_pos _
    unfold sendSide receiving
    dsimp only
    simp only [and_iff_right hs,and_iff_right htop,and_iff_right hl]
    refine Eq.trans ?_ (Reserved.sum_successors ha hg
      (fun j => (kid).sourcePay weight j (paymentScore weight C y j))).symm
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (pkt).More r
    · rw [if_pos hr,dif_pos hr,ht.restricted_child hu b he hl r hr]
      exact ht.child_payment hu b he hl r hr _ _ (fun _ => ht.pay_read hu b he hl r hr C hc)
    · rw [if_neg hr,dif_neg hr]
  · have hl : ¬ 0 < level P V (pkt).tuple := fun h => hs (ht.child_labeled hu b he h)
    simp [sendSide,receiving,hs,hl]

end PacketWitness
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
