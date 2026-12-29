/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleTime
public import IntervalSums.MachineWordsLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Predicate combinators and finite sums for the scalar price calculation
-/
namespace IntervalSums.Machine
open Enumerate

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}
    {p q : ι → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]

theorem PT.decAnd (hp : PT R x (fun i => [decide (p i)]))
    (hq : PT R x (fun i => [decide (q i)])) :
    PT R x (fun i => [decide (p i ∧ q i)]) := by
  apply (hp.ite hq (PT.const hp.input [false])).eq
  intro i
  by_cases h : p i <;> simp [h]

theorem PT.decOr (hp : PT R x (fun i => [decide (p i)]))
    (hq : PT R x (fun i => [decide (q i)])) :
    PT R x (fun i => [decide (p i ∨ q i)]) := by
  apply (hp.ite (PT.const hp.input [true]) hq).eq
  intro i
  by_cases h : p i <;> simp [h]

theorem PT.decNot (hp : PT R x (fun i => [decide (p i)])) :
    PT R x (fun i => [decide (¬ p i)]) := by
  apply (hp.ite (PT.const hp.input [false]) (PT.const hp.input [true])).eq
  intro i
  by_cases h : p i <;> simp [h]

theorem PT.decNatEq (hn : PT R x (fun i => field (n i)))
    (hm : PT R x (fun i => field (m i))) :
    PT R x (fun i => [decide (n i = m i)]) := by
  apply (hn.natRat.eqRat hm.natRat).eq
  intro i
  simp

theorem PT.decNatLe (hn : PT R x (fun i => field (n i)))
    (hm : PT R x (fun i => field (m i))) :
    PT R x (fun i => [decide (n i ≤ m i)]) :=
  Words.Threshold.at_most hn hm

theorem PT.decRat {a b : ι → ℚ} (hp : PT R x (fun i => [decide (p i)]))
    (ha : PT R x (fun i => ratField (a i))) (hb : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (if p i then a i else b i)) := by
  apply (hp.ite ha hb).eq
  intro i
  by_cases h : p i <;> simp [h]

theorem PT.sumInput {Z : ι → Type} [∀ i, Fintype (Z i)] {en : (i : ι) → Z i → Tape}
    (l : (i : ι) → Input (Z i)) (h : PT R x (fun i => table (en i) (l i).data))
    (f : (i : ι) → Z i → ℚ)
    (body : PT (fun j : StepIndex (fun i => (l i).data) => R j.1)
      (fun j => Frame.encode (en j.1 (record (fun i => (l i).data) j)) (x j.1))
      (fun j => ratField (f j.1 (record (fun i => (l i).data) j)))) :
    PT R x (fun i => ratField (∑ z, f i z)) := by
  classical
  apply (h.sumMapRat f body).eq
  intro i
  have he : (l i).data.toFinset = Finset.univ := by ext z; simp [(l i).complete]
  rw [← List.sum_toFinset _ (l i).nodup,he]

theorem PT.sumRange (hn : PT R x (fun i => ticks (n i))) (f : ι → ℕ → ℚ)
    (body : PT (fun j : StepIndex (fun i => List.range (n i)) => R j.1)
      (fun j => Frame.encode (ticks (record (fun i => List.range (n i)) j)) (x j.1))
      (fun j => ratField (f j.1 (record (fun i => List.range (n i)) j)))) :
    PT R x (fun i => ratField (∑ j ∈ Finset.range (n i), f i j)) := by
  apply ((Words.Lists.range_pt hn).sumMapRat f body).eq
  intro i
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]

end IntervalSums.Machine
