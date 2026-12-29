/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Prefixes and duplicate removal for finite lists of records -/
namespace IntervalSums.Machine
variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape} {A : ι → Type}
    {l : (i : ι) → List (A i)} {e : (i : ι) → A i → Tape}
    {a : (i : ι) → A i}

theorem PT.dropRows (h : PT R x (fun i => table (e i) (l i))) (g : PT R x (fun i => ticks (n i)))
    (hle : ∀ i, n i ≤ (l i).length) :
    PT R x (fun i => table (e i) ((l i).drop (n i))) := by
  let idx := fun s : (i : ι) × Fin (n i) => s.1
  let state := fun i k => table (e i) ((l i).drop k)
  have hs : Short (fun s => R (idx s)) (fun s => state s.1 s.2.val) :=
    (h.output.pull idx).mono (fun s => table_drop _ _ _)
  have hl (s : (i : ι) × Fin (n i)) : s.2.val < (l s.1).length :=
    Nat.lt_of_lt_of_le s.2.isLt (hle s.1)
  have step := (PT.id hs).eq (z := fun s => Frame.encode
    (e s.1 ((l s.1)[s.2.val]'(hl s))) (state s.1 (s.2.val+1)))
    (fun s => by unfold state; rw [List.drop_eq_getElem_cons (hl s)]; rfl)
  exact g.iter state (h.eq (by intro; simp only [state,List.drop_zero])) step.right

theorem PT.takeRows (h : PT R x (fun i => table (e i) (l i))) (g : PT R x (fun i => ticks (n i)))
    (hle : ∀ i, n i ≤ (l i).length) :
    PT R x (fun i => table (e i) ((l i).take (n i))) := by
  have t := Words.Threshold.tick_sub h.size g
  have z := h.reverseTable.dropRows t (fun i => by rw [List.length_reverse]; omega)
  exact z.reverseTable.eq (fun i => by
    have := hle i
    rw [List.drop_reverse,List.reverse_reverse,Nat.sub_sub_self this])

theorem PT.notMemRows (h : PT R x (fun i => table (e i) (l i)))
    (g : PT R x (fun i => e i (a i))) (hi : ∀ i, Function.Injective (e i)) :
    TestsPT R x (fun i => a i ∉ l i) := by
  have z := h.localInput
  have v := z.right.comp (g.pull (fun j : StepIndex l => j.1))
  have b := v.same z.left
  have u := (b.ite (PT.const b.input [false]) (PT.const b.input [true])).eq
    (z := fun j => [ScalePT.bit (a j.1 ≠ record l j)]) (by
      intro j
      by_cases he : a j.1 = record l j <;> simp [he,(hi j.1).eq_iff])
  exact (h.everyRows (fun i b => a i ≠ b) u).iffBit (fun i => ⟨fun f h => f _ h rfl,fun f _ h e => f (e ▸ h)⟩)

theorem PT.dedupRows [∀ i, DecidableEq (A i)]
    (h : PT R x (fun i => table (e i) (l i))) (hi : ∀ i, Function.Injective (e i)) :
    PT R x (fun i => table (e i) (l i).dedup) := by
  let s := fun i (r : List (A i)) => table (e i) r.dedup
  have hs : Short (fun j : Back l => R j.1) (fun j => s j.1 (suffix l j)) :=
    h.suffixShort.subtable (a := fun j => (suffix l j).dedup)
      (fun _ => (List.dedup_sublist _).subset) (fun _ => (List.dedup_sublist _).length_le)
  have z := PT.id (h.reverseTable.localInput.left.output.pair hs)
  have v := z.right.notMemRows (l := fun j => (suffix l j).dedup)
    (a := current l) z.left (fun j => hi j.1)
  apply h.foldRight s (PT.const h.input [])
  apply (v.ite z z.right).eq
  intro j
  change (if ScalePT.bit (current l j ∉ (suffix l j).dedup)
    then Frame.encode (e j.1 (current l j)) (s j.1 (suffix l j))
    else s j.1 (suffix l j)) = _
  by_cases hm : current l j ∈ suffix l j <;> simp [s,hm]

end IntervalSums.Machine
