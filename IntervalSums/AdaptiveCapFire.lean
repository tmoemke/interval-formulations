/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapEmit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Testing reachable source / production pairs on tape -/
namespace IntervalSums.Adaptive.Cap.Book
open CutCommonWord Machine
open scoped Classical
noncomputable section

variable {ι : Type} {q n k : ι → ℕ} {x : ι → Tape} {S R A : ι → Type}
    {G : (i : ι) → Grammar (S i) (R i) (A i)}
    {L : (i : ι) → Layout (G i) (n i)} {P : (i : ι) → Config (n i)}
    {B : (i : ι) → Book (L i) (P i)}
    {u : (i : ι) → S i × Store (P i)} {t : (i : ι) → R i}

theorem guard_pt (m : Moves) (h : PT q x (fun i => params (P i)))
    (hs : PT q x (fun i => (B i).node (u i)))
    (ht : PT q x (fun i => (B i).entry (t i)))
    (hu : ∀ i, u i ∈ (B i).frontier (k i)) :
    PT q x (fun i => [decide ((u i).1 = (G i).src (t i) ∧
      (L i).Allowed (P i) (t i,(u i).2))]) := by
  have a := ht.right.right.right.right.left
  have b := m.score h ht.left a.right hs.right
  have test := ht.right.left.ltNat b
  have off := PT.const h.input [false]
  have yes := PT.const h.input [true]
  apply ((hs.left.same a.left).ite (test.ite off yes) off).eq
  intro i
  by_cases e : (u i).1 = (G i).src (t i)
  · obtain ⟨f,r⟩ := (B i).ready (hu i)
    rw [e] at r
    by_cases ok : (L i).Allowed (P i) (t i,(u i).2)
    · have h' := ok.1
      simp only [e,beq_self_eq_true,if_true,decide_eq_true_eq,true_and,ok,decide_true]
      rw [if_neg (not_lt.mpr h')]
    · have h' := lt_of_not_ge (fun le => ok ((L i).allowed_of_test (P i) r le))
      simp [e,ok,h']
  · simp [(B i).si.eq_iff,e]

theorem fire_pt (m : Moves) (h : PT q x (fun i => params (P i)))
    (hs : PT q x (fun i => (B i).node (u i)))
    (ht : PT q x (fun i => (B i).entry (t i)))
    (hu : ∀ i, u i ∈ (B i).frontier (k i)) :
    PT q x (fun i => table (B i).col (fire (L := L i) (u i,t i)).toList) := by
  apply (guard_pt m h hs ht hu).split
  · apply (PT.const (h.input.pull Subtype.val) []).eq
    intro j
    have e := of_decide_eq_false j.property
    rw [fire,dif_neg e]
    rfl
  · let J := {i // decide ((u i).1 = (G i).src (t i) ∧
      (L i).Allowed (P i) (t i,(u i).2)) = true}
    let v := fun j : J => Subtype.mk (p := (L j.val).Allowed (P j.val))
      (t j.val,(u j.val).2) (of_decide_eq_true j.property).2
    have c := col_pt (B := fun j : J => B j.val) (t := v) m
      (h.pull Subtype.val) (ht.pull Subtype.val) (hs.right.pull Subtype.val)
    apply (c.pair (PT.const c.input [])).eq
    intro j
    rw [fire,dif_pos (of_decide_eq_true j.property)]
    rfl

theorem arcs_pt (m : Moves) (h : PT q x (fun i => params (P i)))
    (hs : PT q x (fun i => table (B i).node ((B i).frontier (k i))))
    (ht : PT q x (fun i => table (B i).entry (B i).tt.data)) :
    PT q x (fun i => table (B i).col ((B i).arcs ((B i).frontier (k i)))) := by
  have d := hs.depProduct ht
  have z := d.localInput
  let l := fun i => ((B i).frontier (k i)).product (B i).tt.data
  let ix := fun j : StepIndex l => j.1
  have b := fire_pt (B := fun j => B (ix j)) (k := fun j => k (ix j))
    (u := fun j => (record l j).1) (t := fun j => (record l j).2) m
    (z.right.comp (h.pull ix)) z.left.left z.left.right
    (fun j => (List.mem_product.mp (record_mem l j)).1)
  exact (d.filterMapRows (f := fun i => (B i).col) (fun i => fire (L := L i)) b).dedupRows
    (fun i => (B i).col_inj)

end
end IntervalSums.Adaptive.Cap.Book
