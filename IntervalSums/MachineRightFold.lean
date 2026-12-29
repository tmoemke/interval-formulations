/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineProductPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scanning records from the right

A suffix is the reverse of a prefix of the reversed list. Its length
and the lengths of its records are bounded by the original input.
-/
namespace IntervalSums.Machine
variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {e : (i : ι) → A i → Tape}

theorem Short.subtable (h : Short R (fun i => table (e i) (l i)))
    {a : (i : ι) → List (A i)} (hmem : ∀ i, a i ⊆ l i)
    (hlen : ∀ i, (a i).length ≤ (l i).length) :
    Short R (fun i => table (e i) (a i)) := by
  apply (h.mul ((h.scale 2).inc 1)).mono
  intro i
  apply Nat.le_trans (rows_bound _ (table (e i) (l i)).length ?_)
  · apply Nat.mul_le_mul_right
    rw [List.length_map]
    have := rows_length ((l i).map (e i))
    rw [List.length_map] at this
    exact Nat.le_trans (hlen i) this
  · intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact entry_length _ (hmem i hv)

theorem PT.reverseTable (h : PT R x (fun i => table (e i) (l i))) :
    PT R x (fun i => table (e i) (l i).reverse) := by
  let s := fun i k => table (e i) ((l i).take k).reverse
  have hs : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    apply Short.subtable (h.output.pull (fun j : StepIndex l => j.1))
    · intro j a ha
      exact List.take_subset _ _ (List.mem_reverse.mp ha)
    · intro j
      rw [List.length_reverse,List.length_take]
      exact Nat.min_le_right _ _
  have z := PT.id (h.localInput.left.output.pair hs)
  have init : PT R x (fun i => s i 0) := PT.const h.input []
  have hr := h.fold s init (z.eq (fun j => by
    simp only [s,record,List.take_succ_eq_append_getElem j.2.isLt,
      List.reverse_append,List.reverse_singleton,List.singleton_append,table_cons]))
  exact hr.eq (fun i => by simp only [s,List.take_length])

abbrev Back (l : (i : ι) → List (A i)) := StepIndex (fun i => (l i).reverse)

def suffix (l : (i : ι) → List (A i)) (j : Back l) :=
  ((l j.1).reverse.take j.2.val).reverse

def current (l : (i : ι) → List (A i)) (j : Back l) :=
  record (fun i => (l i).reverse) j

theorem PT.foldRight (h : PT R x (fun i => table (e i) (l i)))
    (s : (i : ι) → List (A i) → Tape) (h0 : PT R x (fun i => s i []))
    (step : PT (fun j : Back l => R j.1)
      (fun j => Frame.encode (e j.1 (current l j)) (s j.1 (suffix l j)))
      (fun j => s j.1 (current l j :: suffix l j))) :
    PT R x (fun i => s i (l i)) := by
  let a := fun i k => s i ((l i).reverse.take k).reverse
  have ha : PT R x (fun i => a i 0) := h0
  have hr := h.reverseTable.fold a ha (step.eq (fun j => by
    simp only [a,suffix,current,record,List.take_succ_eq_append_getElem j.2.isLt,
      List.reverse_append,List.reverse_singleton,List.singleton_append]))
  exact hr.eq (fun i => by simp only [a,List.take_length,List.reverse_reverse])

theorem PT.suffixShort (h : PT R x (fun i => table (e i) (l i))) :
    Short (fun j : Back l => R j.1) (fun j => table (e j.1) (suffix l j)) := by
  apply Short.subtable (h.output.pull (fun j : Back l => j.1))
  · intro j a ha
    exact List.mem_reverse.mp (List.take_subset _ _ (List.mem_reverse.mp ha))
  · intro j
    simp only [suffix,List.length_reverse,List.length_take,Nat.min_le_right]

theorem PT.filterRows (h : PT R x (fun i => table (e i) (l i)))
    (g : (i : ι) → A i → Bool)
    (test : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (e j.1 (record l j)) (x j.1))
      (fun j => [g j.1 (record l j)])) :
    PT R x (fun i => table (e i) ((l i).filter (g i))) := by
  have hb := test.ite (h.localInput.left.pair (PT.const test.input [])) (PT.const test.input [])
  apply (h.collect (fun i v => if g i v then Frame.encode (e i v) [] else []) hb).eq
  intro i
  induction l i with
  | nil => rfl
  | cons u l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    split <;> simp [frame_append]

end IntervalSums.Machine
