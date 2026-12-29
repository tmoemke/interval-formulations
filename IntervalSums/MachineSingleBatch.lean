/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleCut
public import IntervalSums.MachineSingleSlice
public import IntervalSums.MachineLPProducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A product of routed marks on one selected subtree -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Comparison.Pivot.Band.MarkRoute
open Words.Dimensions Words.Threshold

variable {h z l d : ι → ℕ} {u : (i : ι) → Fin (2^k i)}
    {s : (i : ι) → Ordinary.State (n i) (H i) (D i) (S i)}
    {b p q : (i : ι) → Option (Fin (2^k i))}
    {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}

variable {a : ι → ℕ} {t : (i : ι) → Fin (n i+1)}
    {f : ι → ℕ → ℕ → ℚ} {u' : ι → ℕ → ℕ}

theorem Prepared.markBatch
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (ha : PT R x (fun i => ticks (a i)))
    (hN : PT R x (fun i => ticks (l i)))
    (hu : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : κ → ℕ),
      (∀ i, j i < l (ix i)) → PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => ticks (j i)) →
      PT (R ∘ ix) y (fun i => field (u' (ix i) (j i))))
    (hf : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j w : κ → ℕ),
      (∀ i, j i < l (ix i)) → PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => ticks (j i)) → PT (R ∘ ix) y (fun i => ticks (w i)) →
      PT (R ∘ ix) y (fun i => ratField (f (ix i) (j i) (w i)))) :
    Prepared R x (label) (fun i => Automaton.markBatch (t i) (h i)
      (Finset.range (l i)) (fun _ => a i) (u' i) (f i)) := by
  apply Prepared.slice ht.input
  · exact observe_price (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k) (sk := sk) (ak := ak)
      (K := fun _ => 0) (g := fun _ _ => 1) ht hh (PT.const ht.input (ticks 0))
      (fun _ _ _ hy _ => PT.const hy.input (ratField 1))
  intro κ ix y v hy hv
  let ls := fun i => List.range (l (ix i))
  let p := fun s : StepIndex ls => s.1
  let j := record ls
  let r := ix ∘ p
  have js := Words.Lists.range_pt (hy.comp (hN.pull ix))
  have w := js.localInput
  have hj : ∀ i, j i < l (r i) := fun i => List.mem_range.mp (record_mem ls i)
  have old := w.right.comp (hy.pull p)
  have hh' := old.comp (hh.pull r)
  have hv' := w.right.comp (hv.pull p)
  have hz := threshold_pt hh' (old.comp (ha.pull r)) (hu r _ j hj old w.left)
  have gate := markGate_pt (old.comp (hk.pull r)) hh' hz hv'
  have value := hf r _ j _ hj old w.left (cut_pt hh' hz hv')
  let term := fun i u =>
    terminal (h (ix i)) (threshold (h (ix i)) (a (ix i)) (u' (ix i) u)) (f (ix i) u) (v i)
  have htape := (gate.ite value (PT.const gate.input (ratField 1))).eq
    (z := fun s => ratField (term (p s) (j s))) (fun s => by
      dsimp only [r,Function.comp_apply,term,terminal]
      split <;> rfl)
  exact (js.prodMapRat term htape).eq (fun i => by
    rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range])

end IntervalSums.Machine.Single
