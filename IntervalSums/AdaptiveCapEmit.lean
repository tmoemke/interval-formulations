/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Emitting one rule copy
The test on a reachable source is made on the integer counter before
the two children are updated. The output retains the original letters
and additive coefficient vector. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine
open scoped Classical
noncomputable section

/-- Only the record operations depend on the implementation of the tree. -/
structure Moves : Prop where
  score : ∀ {ι : Type} {q n : ι → ℕ} {x : ι → Tape} {P : (i : ι) → Config (n i)}
      {c : ι → Cmd} {K : ι → Cell} {w : ι → Batch},
    PT q x (fun i => params (P i)) → PT q x (fun i => (c i).code) →
    PT q x (fun i => (K i).code) → PT q x (fun i => wire (w i)) →
    PT q x (fun i => field ((c i).step (P i) (K i) (w i)).b)
  move : ∀ {ι : Type} {q n : ι → ℕ} {x : ι → Tape} {P : (i : ι) → Config (n i)}
      {c : ι → Cmd} {K : ι → Cell} {w : ι → Batch},
    PT q x (fun i => params (P i)) → PT q x (fun i => (c i).code) →
    PT q x (fun i => (K i).code) → PT q x (fun i => wire (w i)) →
    PT q x (fun i => wire ((c i).step (P i) (K i) (w i)))

variable {ι : Type} {q : ι → ℕ} {x : ι → Tape}

theorem pass_pt {c : ι → Cmd} {w : ι → Batch} {J : ι → Cell}
    (hc : PT q x (fun i => (c i).code)) (hw : PT q x (fun i => wire (w i)))
    (hj : PT q x (fun i => (J i).code)) :
    PT q x (fun i => wire ((c i).pass (J i) (w i))) := by
  have side := (hc.right.right.left.ltNat hj.firstNat).ite hw.afterNat.right hw.afterNat.left
  have p := (PT.const hw.input (field 0)).append (side.pair (PT.const hw.input View.zero.code))
  apply (hc.right.left.ite p hw).eq
  intro i
  cases c i <;> simp only [Cmd.closes,Cmd.pivot,Cmd.pass,pack,Batch.side,wire,
      Bool.false_eq_true,if_false,if_true]
  split <;> rfl

namespace Book
variable {n : ι → ℕ} {S R A : ι → Type}
    {G : (i : ι) → Grammar (S i) (R i) (A i)}
    {L : (i : ι) → Layout (G i) (n i)} {P : (i : ι) → Config (n i)}
    {B : (i : ι) → Book (L i) (P i)}
    {t : (i : ι) → (L i).Rule (P i)}

theorem part_pt {p : (i : ι) → S i ⊕ A i}
    (hc : PT q x (fun i => ((L i).op (t i).val.1).code))
    (hw : PT q x (fun i => wire (((L i).op (t i).val.1).step (P i)
      ((L i).slot ((G i).src (t i).val.1)) (t i).val.2.val)))
    (hp : PT q x (fun i => Listing.part (B i).state (B i).ak (p i))) :
    PT q x (fun i => Listing.part (B i).node (B i).ak
      (Layout.decorate ((L i).next (P i) (t i)) (p i))) := by
  have tag := hp.eq (z := fun i => Frame.encode [(p i).isRight]
    (Sum.elim (B i).state (B i).ak (p i))) (by intro i; cases p i <;> rfl)
  apply tag.left.split
  · let J := {i // (p i).isRight = false}
    have ex (j : J) : ∃ s, p j.val = .inl s := by
      have := j.property
      cases h : p j.val <;> simp [h] at *
    choose s hs using ex
    have e : PT (fun j : J => q j) (fun j => x j) (fun j => (B j).state (s j)) :=
      (tag.right.pull Subtype.val).eq (by intro j; rw [hs]; rfl)
    have v := pass_pt (hc.pull Subtype.val) (hw.pull Subtype.val) e.right
    apply ((PT.const e.input [false]).pair (e.left.pair v)).eq
    intro j
    rw [hs]
    rfl
  · apply (hp.pull Subtype.val).eq
    intro j
    have := j.property
    cases h : p j.val with
    | inl s => simp [h] at this
    | inr a => rfl

theorem col_pt (m : Moves) (h : PT q x (fun i => params (P i)))
    (he : PT q x (fun i => (B i).entry (t i).val.1))
    (hw : PT q x (fun i => wire (t i).val.2.val)) :
    PT q x (fun i => (B i).col (t i)) := by
  have u := he.right.right
  have a := u.right.right.left
  have v := m.move h he.left a.right hw
  have hp := u.right.right.right
  have z := hp.localInput
  let l := fun i => (G i).parts (t i).val.1
  let ix := fun j : StepIndex l => j.1
  have g := part_pt (B := fun j => B (ix j)) (t := fun j => t (ix j)) (p := record l)
    (z.right.comp (he.left.pull ix)) (z.right.comp (v.pull ix)) z.left
  have out := hp.mapRows (f := fun i => Listing.part (B i).node (B i).ak)
    (fun i => Layout.decorate ((L i).next (P i) (t i))) g
  exact (u.left.pair hw).pair (u.right.left.pair ((a.left.pair hw).pair out))

end Book
end
end IntervalSums.Adaptive.Cap
