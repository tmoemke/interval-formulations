/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounded universal predicates on tape

A check for each row emits a bit. The conjunction succeeds exactly
when filtering for failing rows leaves the empty table. This includes
empty packets and unused levels of a tag.
-/
namespace IntervalSums.Machine

noncomputable def ScalePT.bit (p : Prop) := @decide p (Classical.propDecidable p)

@[simp] theorem ScalePT.bit_true (p : Prop) : bit p = true ↔ p := by simp [bit]
@[simp] theorem ScalePT.bit_false (p : Prop) : bit p = false ↔ ¬p := decide_eq_false_iff_not
@[simp] theorem ScalePT.bit_eq (p q : Prop) : bit p = bit q ↔ (p ↔ q) := decide_eq_decide

abbrev TestsPT {ι : Type} (R : ι → ℕ) (x : ι → Tape) (p : ι → Prop) :=
  PT R x (fun i => [ScalePT.bit (p i)])

variable {ι : Type} {R n : ι → ℕ} {x y : ι → Tape} {p q : ι → Prop}

theorem PT.truth [∀ i, Decidable (p i)] (h : PT R x (fun i => [decide (p i)])) :
    TestsPT R x p :=
  h.eq (fun i => by simp only [ScalePT.bit,List.cons.injEq,decide_eq_decide,iff_self,and_self])

theorem PT.iffBit (h : TestsPT R x p) (e : ∀ i, p i ↔ q i) : TestsPT R x q :=
  h.eq (fun i => by rw [propext (e i)])

theorem PT.trueBit (hx : Short R x) (h : ∀ i, p i) : TestsPT R x p :=
  (PT.const hx [true]).eq (fun i => by simp [h i])

theorem PT.falseBit (hx : Short R x) (h : ∀ i, ¬p i) : TestsPT R x p :=
  (PT.const hx [false]).eq (fun i => by simp [h i])

theorem PT.andBit (h : TestsPT R x p) (g : TestsPT R x q) : TestsPT R x (fun i => p i ∧ q i) := by
  apply (h.ite g (PT.const h.input [false])).eq
  intro i
  by_cases a : p i <;> simp [a]

theorem PT.impBit (h : TestsPT R x p) (g : TestsPT R x q) : TestsPT R x (fun i => p i → q i) := by
  apply (h.ite g (PT.const h.input [true])).eq
  intro i
  by_cases a : p i <;> simp [a]

theorem PT.whenBit (h : TestsPT R x p)
    (g : ∀ {κ : Type} (a : κ → ι), (∀ j, p (a j)) → TestsPT (R ∘ a) (x ∘ a) (q ∘ a)) :
    TestsPT R x (fun i => p i → q i) := by
  apply h.split
  · exact PT.trueBit (h.input.pull Subtype.val) (fun j hp =>
      False.elim ((ScalePT.bit_false _).mp j.property hp))
  · let a := fun j : {i // ScalePT.bit (p i) = true} => j.val
    have hp := fun j : {i // ScalePT.bit (p i) = true} => (ScalePT.bit_true _).mp j.property
    exact (g a hp).iffBit (fun j => by simp [a,hp j])

theorem PT.fixedAll {α : Type} [Fintype α] (f : ι → α → Prop)
    (hx : Short R x) (h : ∀ a, TestsPT R x (fun i => f i a)) :
    TestsPT R x (fun i => ∀ a, f i a) := by
  classical
  suffices hh : ∀ s : Finset α, TestsPT R x (fun i => ∀ a ∈ s, f i a) from
    (hh Finset.univ).iffBit (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact PT.trueBit hx (by simp)
  | insert a s _ ih => exact ((h a).andBit ih).iffBit (by simp)

theorem PT.everyRows {A : ι → Type} {l : (i : ι) → List (A i)} {en : (i : ι) → A i → Tape}
    (h : PT R x (fun i => table (en i) (l i))) (f : (i : ι) → A i → Prop)
    (body : TestsPT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (en j.1 (record l j)) (x j.1))
      (fun j => f j.1 (record l j))) :
    TestsPT R x (fun i => ∀ a ∈ l i, f i a) := by
  have failed := h.filterRows (fun i a => !(ScalePT.bit (f i a)))
    ((body.ite (PT.const body.input [false]) (PT.const body.input [true])).eq
      (fun j => by dsimp only; cases ScalePT.bit (f j.1 (record l j)) <;> rfl))
  apply (failed.size.countNat.decNatEq (m := fun _ => 0) (PT.const h.input _)).truth.iffBit
  intro i
  simp [List.filter_eq_nil_iff]

theorem PT.everyRange (h : PT R x (fun i => ticks (n i))) (f : ι → ℕ → Prop)
    (body : ∀ {κ : Type} (a : κ → ι) (j : κ → ℕ) (y : κ → Tape), (∀ v, j v < n (a v)) →
      PT (R ∘ a) y (x ∘ a) → PT (R ∘ a) y (fun v => ticks (j v)) →
      TestsPT (R ∘ a) y (fun v => f (a v) (j v))) :
    TestsPT R x (fun i => ∀ j < n i, f i j) := by
  have g := Words.Lists.range_pt h
  let l := fun i => List.range (n i)
  apply (g.everyRows f (body (fun j : StepIndex l => j.1) (record l) _
    (fun j => List.mem_range.mp (record_mem l j)) g.localInput.right g.localInput.left)).iffBit
  simp

end IntervalSums.Machine
