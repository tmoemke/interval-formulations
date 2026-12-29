/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every plan of a rule of bounded arity

The induction on the arity bound constructs a finite control. Empty
rules and both kinds of nonempty head are distinguished from the
actual bits of the input.
-/

namespace IntervalSums.Machine.Common
open CutCommonWord
variable {r : Nat} {ι : Type} {R : ι → Nat} {x : ι → Tape} {d : ι → Data}
    {u : (i : ι) → (d i).V} {ps : (i : ι) → List ((d i).S ⊕ (d i).A)}

def letter {S A : Type} : S ⊕ A → Bool
  | .inl _ => false
  | .inr _ => true

def payload (d : Data) : d.S ⊕ d.A → Tape
  | .inl s => d.state s
  | .inr a => d.label a

theorem consPT (ih : Generate r)
    (hg : PT R x (fun i => (d i).graph))
    (hu : PT R x (fun i => (d i).vertex (u i)))
    (hp : PT R x (fun i => table (d i).part (ps i))) (hl : ∀ i, (ps i).length ≤ r)
    {z : (i : ι) → (d i).S ⊕ (d i).A}
    (hz : PT R x (fun i => (d i).part (z i))) :
    PT R x (fun i => (d i).paths (z i :: ps i) (u i)) := by
  have t := hz.eq (z := fun i => Frame.encode [letter (z i)] (payload (d i) (z i)))
    (by intro i; cases z i <;> rfl)
  apply t.left.split
  · let idx := fun j : {i // letter (z i) = false} => j.val
    have hh (j) : ∃ s, z (idx j) = Sum.inl s := by
      have h : letter (z (idx j)) = false := j.property
      cases e : z (idx j) <;> simp_all [letter]
    choose s hs using hh
    have h := (hz.pull idx).eq (z := fun j => Frame.encode [false] ((d (idx j)).state (s j)))
      (by intro j; rw [hs]; rfl)
    apply (childPT ih (hg.pull idx) (hu.pull idx) (hp.pull idx) (fun j => hl _)
      (s := s) h.right).eq
    intro j
    rw [hs j]
  · let idx := fun j : {i // letter (z i) = true} => j.val
    have hh (j) : ∃ a, z (idx j) = Sum.inr a := by
      have h : letter (z (idx j)) = true := j.property
      cases e : z (idx j) <;> simp_all [letter]
    choose a ha using hh
    have h := (hz.pull idx).eq (z := fun j => Frame.encode [true] ((d (idx j)).label (a j)))
      (by intro j; rw [ha]; rfl)
    apply (letterPT ih (hg.pull idx) (hu.pull idx) (hp.pull idx) (fun j => hl _)
      (a := a) h.right).eq
    intro j
    rw [ha j]


theorem nilPT (hu : PT R x (fun i => (d i).vertex (u i))) (hl : ∀ i, ps i = []) :
    PT R x (fun i => (d i).paths (ps i) (u i)) := by
  have e := PT.const hu.input []
  apply ((hu.pair e).pair e).eq
  intro i
  rw [hl]
  rfl

theorem generate (r : Nat) : Generate r := by
  induction r with
  | zero =>
    intro ι R x d u ps _ hu _ hl
    exact nilPT hu (fun i => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hl i)))
  | succ r ih =>
    intro ι R x d u ps hg hu hp hl
    have empty := (hp.size.countNat.same (PT.const hp.input (field 0))).eq
      (z := fun i => [decide ((ps i).length = 0)]) (by
        intro i
        by_cases h : (ps i).length = 0
        · simp [h]
        · have ne : field (ps i).length ≠ field 0 := fun e => h (Codec.nat.injective e)
          simp [h,ne])
    apply empty.split
    · let idx := fun j : {i // decide ((ps i).length = 0) = false} => j.val
      have hh (j) : ∃ a as, ps (idx j) = a :: as := by
        have hn : (ps (idx j)).length ≠ 0 := of_decide_eq_false j.property
        cases e : ps (idx j) with
        | nil => simp [e] at hn
        | cons a as => exact ⟨_,_,rfl⟩
      choose a as ha using hh
      have h := (hp.pull idx).eq (z := fun j =>
        Frame.encode ((d (idx j)).part (a j)) (table (d (idx j)).part (as j)))
        (by intro j; rw [ha]; rfl)
      have hs (j) : (as j).length ≤ r := by
        have hw := hl (idx j)
        rw [ha,List.length_cons] at hw
        omega
      apply (consPT ih (hg.pull idx) (hu.pull idx) h.right hs (z := a) h.left).eq
      intro j
      rw [ha j]
    · exact nilPT (hu.pull Subtype.val) (fun j => List.length_eq_zero_iff.mp
        (of_decide_eq_true j.property))

end IntervalSums.Machine.Common
