/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFoldPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Table generation with shared input

The control retains a copy of the input along with the partial output.
It may consult the input for every row. The length of a prefix of the
output is bounded by the number of input rows times the time and space
bound for one row, uniformly even when row sizes vary.
-/
namespace IntervalSums.Machine
variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {enc : (i : ι) → A i → Tape}

theorem flat_bound {α : Type} (l : List α) (f : α → Tape)
    (k : Nat) (h : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) (h a List.mem_cons_self)

theorem PT.collect (h : PT R x (fun i => table (enc i) (l i)))
    (f : (i : ι) → A i → Tape)
    (body : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (enc j.1 (record l j)) (x j.1))
      (fun j => f j.1 (record l j))) :
    PT R x (fun i => (l i).flatMap (f i)) := by
  let out := fun i k => ((l i).take k).flatMap (f i)
  let s := fun i k => Frame.encode (x i) (out i k)
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,out,List.take_zero,List.flatMap_nil] using
      (PT.id h.input).pair (PT.const h.input [])
  obtain ⟨d,hd⟩ := body.output
  have bound : ∀ i, ∀ a ∈ l i, (f i a).length ≤ (R i+2)^d := by
    intro i a ha
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
    exact hd ⟨i,k,hk⟩
  have ho : Short (fun j : StepIndex l => R j.1) (fun j => out j.1 j.2.val) := by
    apply ((h.size.count_bound.mul (((Bound.base R).inc 2).pow d)).pull
      (fun j : StepIndex l => j.1)).mono
    intro j
    apply Nat.le_trans (flat_bound ((l j.1).take j.2.val) (f j.1) ((R j.1+2)^d)
      (fun a ha => bound _ a (List.take_subset _ _ ha)))
    exact Nat.mul_le_mul_right _ (by rw [List.length_take]; exact Nat.min_le_right _ _)
  have ha : Short (fun j : StepIndex l => R j.1)
      (fun j => enc j.1 (record l j)) := by
    apply body.input.mono
    intro j
    simp only [Frame.length_encode]
    omega
  have hx := h.input.pull (fun j : StepIndex l => j.1)
  have z := PT.id (ha.pair (Short.pair hx ho))
  have g := (z.left.pair z.right.left).comp body
  have step := z.right.left.pair (z.right.right.append g)
  have result := h.fold s init (step.eq (fun j => by
    simp only [s,out,List.take_succ_eq_append_getElem j.2.isLt,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,record]))
  exact result.right.eq (fun i => by simp only [out,List.take_length])

end IntervalSums.Machine
