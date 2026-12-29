/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import IntervalSums.PatternRolesWatchRoute
public import IntervalSums.RankArms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Four slots per distance and step on the paths to a meeting

Fix a node of the rank tree. The side of the current arm and the side
of the source specify a copy. The distance and step specify the upward
row. The same allocation works on the way back and at the meeting,
where the two preceding children determine the split.
-/
namespace IntervalSums.RankData
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.PatternRoles
noncomputable section

variable {n H : ℕ} (X : RankData n H) {m u x h t i j : ℕ}

/-- At the first meeting, the preceding pair of ancestors consists
precisely of the left and right children of the meeting. -/
theorem meeting_children (hs : i / 2^t ≠ (i+1) / 2^t)
    (hl : i / 2^(t+1) = x) (hr : (i+1) / 2^(t+1) = x) :
    i / 2^t = 2*x ∧ (i+1) / 2^t = 2*x+1 := by
  rw [pow_succ,← Nat.div_div_eq_div_mul] at hl hr
  have he : i / 2^t ≤ (i+1) / 2^t := Nat.div_le_div_right (Nat.le_succ i)
  omega

theorem meeting_unique (hi : i ∈ X.occupied h) (hi' : i+1 ∈ X.occupied h)
    (hj : j ∈ X.occupied h) (hj' : j+1 ∈ X.occupied h)
    (si : i/2^t ≠ (i+1)/2^t) (sj : j/2^t ≠ (j+1)/2^t)
    (li : i / 2^(t+1) = x) (ri : (i+1) / 2^(t+1) = x)
    (lj : j / 2^(t+1) = x) (rj : (j+1) / 2^(t+1) = x) :
    i = j :=
  X.arm_unique hi hi' hj hj' si sj false
    ((meeting_children si li ri).1.trans (meeting_children sj lj rj).1.symm)

/-- Both directions are represented. The record travels up when
`right = sourceRight` and returns on the other arm. At the meeting both
arm choices are allowed. -/
@[ext] structure Arm (m u x : ℕ) where
  h : ℕ
  i : ℕ
  k : Fin (Full.cap m)
  t : ℕ
  right : Bool
  sourceRight : Bool
  left_mem : i ∈ X.occupied h
  right_mem : i+1 ∈ X.occupied h
  height : h+t = u
  within : t ≤ k.val
  separate : ∀ s, s < k.val → i/2^s ≠ (i+1)/2^s
  meet : i/2^k.val = (i+1)/2^k.val
  node : (if right then (i+1)/2^t else i/2^t) = x

namespace Arm
variable {X} (a : X.Arm m u x)

def blockIndex := if a.sourceRight then a.i+1 else a.i

theorem block_mem : a.blockIndex ∈ X.occupied a.h := by
  unfold blockIndex
  split
  · exact a.right_mem
  exact a.left_mem

include a in
theorem node_mem : x ∈ X.occupied u := by
  have hl := X.ancestor_mem a.left_mem a.t
  have hr := X.ancestor_mem a.right_mem a.t
  rw [a.height] at hl hr
  have hc := a.node
  split at hc
  · exact hc ▸ hr
  exact hc ▸ hl

theorem meeting_node (he : a.t = a.k.val) :
    a.i/2^a.t = x ∧ (a.i+1)/2^a.t = x := by
  have hc := a.node
  rw [he,a.meet,ite_self] at hc
  rw [he,a.meet]
  exact ⟨hc,hc⟩

theorem distance_pos : 0 < a.k.val := by
  by_contra! h
  have hm := a.meet
  simp [Nat.eq_zero_of_le_zero h] at hm

def route : Route m := ⟨a.k,.inl ⟨a.t,by have := a.within; omega⟩⟩

theorem level : Route.level a.route = none := rfl

def scope : GridFit.Origin.Scope a.route.1 := GridFit.Origin.full a.route.1

theorem scope_level : a.scope.level = Route.level a.route := rfl

/-- Below the split the relevant physical boundary remains at the
endpoint of this node, even if some ranks were skipped. -/
theorem boundary (hs : a.t < a.k.val) :
    (if a.right then (X.block u x).lo else (X.block u x).hi + 1) =
      (X.block a.h a.i).hi + 1 := by
  have he := X.extreme a.left_mem a.right_mem (a.separate _ hs)
  rw [a.height] at he
  have hc := a.node
  split
  · rename_i h
    rw [if_pos h] at hc
    exact (congrArg (fun y => (X.block u y).lo) hc.symm).trans
      (he.2.trans (X.touch a.left_mem a.right_mem).symm)
  · rename_i h
    rw [if_neg h] at hc
    exact congrArg (· + 1) ((congrArg (fun y => (X.block u y).hi) hc.symm).trans he.1)

def colors : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

def slot : Fin 4 × Route m := (colors (a.right,a.sourceRight),a.route)

private def step (d : Route m) : ℕ := Sum.elim Fin.val Fin.val d.2

private theorem index_eq (b : X.Arm m u x) (hh : a.h = b.h)
    (hk : a.k = b.k) (ht : a.t = b.t) (hr : a.right = b.right) : a.i = b.i := by
  have hj : b.i ∈ X.occupied a.h := hh.symm ▸ b.left_mem
  have hj' : b.i+1 ∈ X.occupied a.h := hh.symm ▸ b.right_mem
  rcases a.within.lt_or_eq with hs | he
  · have hb := b.node
    rw [← hr,← ht] at hb
    exact X.arm_unique a.left_mem a.right_mem hj hj' (a.separate _ hs)
      (b.separate _ (hk ▸ hs)) a.right (a.node.trans hb.symm)
  have he' : b.t = b.k.val := ht.symm.trans (he.trans (congrArg Fin.val hk))
  have hd : a.t-1+1 = a.t := Nat.sub_add_cancel (he.symm ▸ a.distance_pos)
  have ha := a.meeting_node he
  have hb := b.meeting_node he'
  have hs : a.t-1 < a.k.val := by omega
  apply X.meeting_unique (t := a.t-1) (x := x) a.left_mem a.right_mem hj hj'
    (a.separate _ hs) (b.separate _ (hk ▸ hs))
  · rw [hd]; exact ha.1
  · rw [hd]; exact ha.2
  · rw [hd,ht]; exact hb.1
  · rw [hd,ht]; exact hb.2

theorem slot_injective : Function.Injective (slot (X := X) (m := m) (u := u) (x := x)) := by
  intro a b he
  have hc := colors.injective (congrArg Prod.fst he)
  have hk : a.k = b.k := congrArg (fun z => z.2.1) he
  have ht : a.t = b.t := congrArg (fun z : Fin 4 × Route m => step z.2) he
  have hh : a.h = b.h := by have := a.height; have := b.height; omega
  have hr : a.right = b.right := congrArg Prod.fst hc
  exact Arm.ext hh (a.index_eq b hh hk ht hr) hk ht hr (congrArg Prod.snd hc)

end Arm

def armSlots (m u x : ℕ) : X.Arm m u x ↪ Fin 4 × Route m :=
  ⟨Arm.slot,Arm.slot_injective⟩

instance armFinite (m u x : ℕ) : Fintype (X.Arm m u x) :=
  Fintype.ofInjective (X.armSlots m u x) (X.armSlots m u x).injective

theorem arm_multiplicity (m u x : ℕ) (d : Route m) :
    Fintype.card {a : X.Arm m u x // a.route = d} ≤ 4 := by
  refine le_trans ?_ (Fintype.card_fin 4).le
  apply Fintype.card_le_of_injective (fun a => a.val.slot.1)
  exact fun a b he => Subtype.ext ((X.armSlots m u x).injective
    (Prod.ext he (a.property.trans b.property.symm)))

/-- Use the four indicated copies in any larger physical catalogue. -/
def armPositions {e : ℕ} (m u x : ℕ) (c : Fin 4 ↪ Fin e) :
    X.Arm m u x ↪ Fin e × Route m :=
  ⟨fun a => (c a.slot.1,a.route),fun a b he => by
    have hr := congrArg Prod.snd he
    exact (X.armSlots m u x).injective (Prod.ext (c.injective (congrArg Prod.fst he)) hr)⟩

/-- Construct the record directly from the first common ancestor of
two consecutive occupied blocks. This includes the meeting step. -/
def armOfMeeting {d : ℕ} (hi : i ∈ X.occupied h) (hi' : i+1 ∈ X.occupied h)
    (hj : Shift.Joined i i (i+1) d)
    (hk : Shift.meeting i i (i+1) d < Full.cap m)
    (ht : t ≤ Shift.meeting i i (i+1) d) (right sourceRight : Bool) :
    X.Arm m (h+t) (if right then (i+1)/2^t else i/2^t) where
  h := h
  i := i
  k := ⟨_,hk⟩
  t := t
  right := right
  sourceRight := sourceRight
  left_mem := hi
  right_mem := hi'
  height := rfl
  within := ht
  separate s hs he := (Shift.meeting_spec hj).2.2 s hs ⟨rfl,he⟩
  meet := (Shift.meeting_spec hj).2.1.2
  node := rfl

end
end IntervalSums.RankData
