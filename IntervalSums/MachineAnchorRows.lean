/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAnchorSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Replacing input masses by endpoint representatives on tape -/
namespace IntervalSums.Machine.GramLP
open scoped Classical

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {u : (i : ι) → I i}

private theorem compareDec {P : Prop} (d f : Decidable P) : @decide P d = @decide P f := by
  rw [Subsingleton.elim d f]

private theorem firstMatch {l : (i : ι) → List (I i)}
    (h : PT R x (fun i => assoc (p i).key (p i).entry (l i)))
    (hu : PT R x (fun i => (p i).key (u i))) (hm : ∀ i, u i ∈ l i) :
    PT R x (fun i => [decide ((l i).head? = some (u i))]) := by
  have hh (i : ι) : ∃ a s, l i = a :: s := by
    cases e : l i with
    | nil => simpa [e] using hm i
    | cons a s => exact ⟨a,s,rfl⟩
  choose a s hs using hh
  have hc : PT R x (fun i => Frame.encode
      (Frame.encode ((p i).key (a i)) ((p i).entry (a i)))
      (assoc (p i).key (p i).entry (s i))) :=
    h.eq (fun i => by rw [hs i]; rfl)
  apply (hc.left.left.same hu).eq
  intro i
  simp only [hs,List.head?_cons,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_iff,Option.some.injEq]
  exact (p i).key_inj.eq_iff

theorem chosen_pt (b : Bool)
    (h : PT R x (fun i => (p i).input)) (hu : PT R x (fun i => (p i).key (u i))) :
    PT R x (fun i => [decide ((p i).chosen (u i) b)]) := by
  let l := fun i => (p i).qs.data
  let ix := fun j : StepIndex l => j.1
  have v := queryData h hu
  have ht : PT R x (fun i => field ((p i).d.endpoints (u i,b))) := by
    cases b
    · exact v.right.right.left
    · exact v.right.right.right
  have data := namedEntries h
  unfold assoc at data
  have z := data.localInput
  have same := z.left.right.left.countNat.decNatEq (z.right.comp (v.left.countNat.pull ix))
  have q := z.right.comp (ht.pull ix)
  have hits := same.decAnd ((z.left.right.right.right.left.decNatEq q).decOr
    (z.left.right.right.right.right.decNatEq q))
  have hf := data.filterRows (fun i => (p i).hits ((p i).d.level (p i).ε (p i).qs (u i))
    ((p i).d.endpoints (u i,b))) hits
  unfold Request.chosen Request.incident
  refine (firstMatch hf hu ?_).eq ?_
  intro i
  exact List.mem_filter.mpr ⟨(p i).qs.complete _, by cases b <;> simp [Request.hits]⟩
  intro i
  simp only [List.cons.injEq,and_true]
  exact compareDec _ _

theorem representativeRows (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (fun j => Frame.encode (ratField ((p i).representative j))
      (Frame.encode (field ((p i).d.endpoints (j,false))) (field ((p i).d.endpoints (j,true)))))
      (p i).qs.data) := by
  let ix := fun j : StepIndex (fun i => (p i).qs.data) => j.1
  have data := namedEntries h
  unfold assoc at data
  have z := data.localInput
  have hp := z.right.comp (h.pull ix)
  have hc := (chosen_pt false hp z.left.left).decOr (chosen_pt true hp z.left.left)
  have g := hc.decRat (a := fun _ => 1) (b := fun _ => 0) (PT.const hc.input _) (PT.const hc.input _)
  exact data.tabulate _ (g.pair z.left.right.right.right)

end IntervalSums.Machine.GramLP
