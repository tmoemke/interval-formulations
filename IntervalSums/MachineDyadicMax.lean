/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicBudget
public import IntervalSums.MachinePathLayout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a maximum from a binary table

The running accumulator is either zero or an entry of the table.
Its encoded length is bounded even when the entries are large.
-/

namespace IntervalSums.Machine
open Finset

theorem PT.supNat {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
    {R : ι → Nat} {x : ι → Tape} {l : (i : ι) → List (A i)}
    {f : (i : ι) → A i → Nat}
    (h : PT R x (fun i => table (fun a => field (f i a)) (l i)))
    (hl : ∀ i a, a ∈ l i) :
    PT R x (fun i => field (univ.sup (f i))) := by
  classical
  let s := fun i k => field (((l i).take k).toFinset.sup (f i))
  have h0 := (PT.const h.input (field 0)).eq (z := fun i => s i 0) (by
    intro i
    simp [s])
  let idx := fun j : StepIndex l => j.1
  have hs : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    refine ((h.output.pull idx).inc (field 0).length).mono ?_
    intro j
    by_cases hn : ((l j.1).take j.2.val).toFinset.Nonempty
    · obtain ⟨a,_,eq⟩ := exists_mem_eq_sup _ hn (f j.1)
      dsimp only [s,idx]
      rw [eq]
      exact (entry_length (fun a => field (f j.1 a)) (hl j.1 a)).trans (Nat.le_add_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      simp only [s,hn,Finset.sup_empty]
      exact Nat.le_add_left _ _
  have ht := PT.id (h.localInput.left.output.pair hs)
  have he := (ht.left.maxNat ht.right).eq (z := fun j => s j.1 (j.2.val+1)) (by
    intro j
    simp only [s,record,List.take_succ_eq_append_getElem j.2.isLt,List.toFinset_append,
      List.toFinset_cons,List.toFinset_nil,Finset.union_insert,Finset.union_empty,Finset.sup_insert])
  apply (h.fold s h0 he).eq
  intro i
  have hh : (l i).toFinset = univ := by ext a; simp [hl]
  simp [s,hh]

end IntervalSums.Machine
