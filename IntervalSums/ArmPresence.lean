/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmTransferEdge
public import IntervalSums.DownPresenceTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Which child inherits an arm?

One step below a meeting, the preceding pair of ancestors consists
of the two children of the meeting. Further below the meeting the
left arm uses the right child and the right arm uses the left child.
Thus the parent slot and one turn bit suffice to determine presence.
-/
namespace IntervalSums.RankData
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x u' x' P : ℕ} {C C' : Cuts} {Ω I : Type} {X X' : RankData n H}

namespace Arm
variable (a : X'.Arm m u' x')

def lower :=
  if a.right then (a.i+1)/2^(a.t-1) else a.i/2^(a.t-1)

theorem lower_parent (ht : 0 < a.t) : a.lower / 2 = x' := by
  have he := a.node
  have hl : ∀ i : ℕ, i/2^(a.t-1)/2 = i/2^a.t := by
    intro i
    rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.sub_add_cancel ht]
  unfold lower
  split
  · rename_i h
    rw [if_pos h] at he
    exact (hl _).trans he
  · rename_i h
    rw [if_neg h] at he
    exact (hl _).trans he

theorem lower_mod (ht : 0 < a.t) :
    a.lower % 2 = if a.t = a.k.val then a.right.toNat else (!a.right).toNat := by
  have hw := a.within
  have hs := a.separate (a.t-1) (by omega)
  have he : (a.i+1)/2^(a.t-1) = a.i/2^(a.t-1)+1 := by
    by_cases h : 2^(a.t-1) ∣ a.i+1
    · exact Nat.succ_div_of_dvd h
    exact (hs (Nat.succ_div_of_not_dvd h).symm).elim
  have hl : ∀ i : ℕ, i/2^a.t = i/2^(a.t-1)/2 := by
    intro i
    rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.sub_add_cancel ht]
  rcases hw.lt_or_eq with h|h
  · have hd := a.separate a.t h
    rw [hl,hl (a.i+1)] at hd
    rw [if_neg h.ne]
    cases hr : a.right <;> simp only [lower,hr,Bool.false_eq_true,if_false,if_true,
      Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega
  · have hd := a.meet
    rw [← h,hl,hl (a.i+1)] at hd
    rw [if_pos h]
    cases hr : a.right <;> simp only [lower,hr,Bool.false_eq_true,if_false,if_true,
      Bool.toNat_false,Bool.toNat_true] <;> omega

variable (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : 0 < a.t) (hb : x%2 = a.lower%2)

/-- A positive-step arm has a predecessor at the indicated child. -/
def down : X.Arm m u x where
  h := a.h
  i := a.i
  k := a.k
  t := a.t-1
  right := a.right
  sourceRight := a.sourceRight
  left_mem := hX ▸ a.left_mem
  right_mem := hX ▸ a.right_mem
  height := by have := a.height; omega
  within := (Nat.sub_le _ _).trans a.within
  separate := a.separate
  meet := a.meet
  node := by
    change a.lower = x
    have := a.lower_parent ht
    omega

theorem same_down : (a.down hX hu hx ht hb).Same a := ⟨hX.symm,rfl,rfl,rfl,rfl⟩

end Arm

namespace Cuts

def positiveArm (s : Fin 16 × Route m) : Prop :=
  match s.2.2 with
  | .inl t => 0 < t.val
  | .inr _ => False

/-- Required parity of the child index at a parent position. -/
def armBit (s : Fin 16 × Route m) : ℕ :=
  let right := (Arm.colors.symm ⟨s.1.val % 4,Nat.mod_lt _ (by decide)⟩).1
  if atMeeting s then right.toNat else (!right).toNat

theorem arm_bit (a : X.Arm m u x) (ht : 0 < a.t) :
    armBit (Paths.slot colors (.inl a)) = a.lower%2 := by
  let c := Arm.colors (a.right,a.sourceRight)
  have hc : Arm.colors.symm ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ = (a.right,a.sourceRight) := by
    rw [show (⟨c.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
      Fin.ext (Nat.mod_eq_of_lt c.isLt)]
    exact Arm.colors.symm_apply_apply _
  rw [a.lower_mod ht]
  unfold armBit
  change (let right := (Arm.colors.symm ⟨c.val%4,Nat.mod_lt _ (by decide)⟩).1
    if atMeeting (Paths.slot colors (.inl a)) then right.toNat else (!right).toNat) = _
  rw [hc]
  simp only [show atMeeting (Paths.slot colors (.inl a)) ↔ a.t = a.k.val from Iff.rfl]

theorem arm_up_bit (a : X.Arm m u x) (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : a.t < a.k.val) :
    x%2 = armBit (Paths.slot colors (.inl (a.up hX hu hx ht))) := by
  rw [arm_bit _ (Nat.succ_pos a.t)]
  exact congrArg (· % 2) a.node.symm

theorem arm_up_back (s : Fin 16 × Route m) (hs : beforeMeeting s) :
    positiveArm (upSlot s) ∧ backSlot (upSlot s) = s := by
  rcases s with ⟨b,k,i|i⟩
  · change i.val < k.val at hs
    change 0 < min (i.val+1) k.val ∧
      (b,(⟨k,.inl ⟨min (i.val+1) k.val-1,by omega⟩⟩ : Route m)) = (b,⟨k,.inl i⟩)
    simp only [min_eq_left (show i.val+1 ≤ k.val from hs),Nat.add_sub_cancel]
    exact ⟨Nat.succ_pos _,trivial⟩
  exact False.elim hs

theorem down_arm_slot (a : X'.Arm m u' x') (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : 0 < a.t) (hb : x%2 = a.lower%2) :
    backSlot (Paths.slot colors (.inl a)) =
      Paths.slot colors (.inl (a.down hX hu hx ht hb)) := rfl

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)

include hr hr' hw hw'

theorem arm_cells {a : r.X.Arm m u r.x} {b : r'.X.Arm m u' r'.x} (h : a.Same b) :
    pathCells (placement node d hn) w (Paths.slot colors (.inl a)) =
      pathCells (placement node' d hn) w' (Paths.slot colors (.inl b)) := by
  rw [pathCells_arm node d hn r hr w hw a,pathCells_arm node' d hn r' hr' w' hw' b]
  simp only [Arm.blockIndex,h.height,h.direction,h.left,h.distance,h.ranks]

include hX hu hx

theorem arm_child_enabled (s : Fin 16 × Route m) (hs : positiveArm s)
    (he : Placement.enabled w'.1 s) (hb : r.x%2 = armBit s) :
    Placement.enabled w.1 (backSlot s) ∧
      pathCells (placement node d hn) w (backSlot s) = pathCells (placement node' d hn) w' s := by
  obtain ⟨z,hz⟩ := enabled_path node' d hn r' hr' w' hw' s he
  subst s
  cases z with
  | inl a =>
    have hp := hb.trans (arm_bit a hs)
    rw [down_arm_slot a hX hu hx hs hp]
    exact ⟨enabled node d hn r hr w hw _,
      arm_cells node node' d hn r r' hr hr' w w' hw hw' (a.same_down hX hu hx hs hp)⟩
  | inr v => exact False.elim hs

theorem arm_parent_enabled (s : Fin 16 × Route m) (hs : beforeMeeting s)
    (he : Placement.enabled w.1 s) :
    Placement.enabled w'.1 (upSlot s) ∧ r.x%2 = armBit (upSlot s) ∧
      pathCells (placement node d hn) w s = pathCells (placement node' d hn) w' (upSlot s) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw s he
  subst s
  cases z with
  | inl a =>
    rw [arm_up_slot a hX hu hx hs]
    exact ⟨enabled node' d hn r' hr' w' hw' _,arm_up_bit a hX hu hx hs,
      arm_cells node node' d hn r r' hr hr' w w' hw hw' (a.same_up hX hu hx hs)⟩
  | inr v => exact False.elim hs

theorem arm_parent_iff (s : Fin 16 × Route m) (hs : beforeMeeting s) :
    Placement.enabled w.1 s ↔ Placement.enabled w'.1 (upSlot s) ∧ r.x%2 = armBit (upSlot s) := by
  constructor
  · intro he
    obtain ⟨hp,hb,_⟩ := arm_parent_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hs he
    exact ⟨hp,hb⟩
  rintro ⟨he,hb⟩
  obtain ⟨hp,hy⟩ := arm_up_back s hs
  rw [← hy]
  exact (arm_child_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hp he hb).1

theorem arm_cells_eq (s : Fin 16 × Route m) (hs : beforeMeeting s) :
    pathCells (placement node d hn) w s =
      if r.x%2 = armBit (upSlot s) then pathCells (placement node' d hn) w' (upSlot s)
      else none := by
  by_cases he : Placement.enabled w.1 s
  · obtain ⟨_,hb,hc⟩ := arm_parent_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hs he
    rw [if_pos hb,hc]
  rw [pathCells_missing node d hn r hr w hw s he]
  split
  · rename_i hb
    apply Eq.symm
    apply pathCells_missing node' d hn r' hr' w' hw'
    exact fun hp => he ((arm_parent_iff node node' d hn r r' hr hr' w w' hw hw'
      hX hu hx _ hs).mpr ⟨hp,hb⟩)
  rfl

end Cuts
end
end IntervalSums.RankData
