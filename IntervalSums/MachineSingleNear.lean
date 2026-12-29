/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSeek

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Evaluating a batch of marks on the selected side of a cut -/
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
    {r : ι → Bool} {f : ι → ℕ → ℕ → ℚ}

theorem side_pt (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hr : PT R x (fun i => [r i]))
    (hv : PT R x (fun i => LPPT.tuple (sk i) (ak i) (v i))) :
    PT R x (fun i => [onSide (t i) (h i) (r i) (v i)]) := by
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  have src := source_pt hh hv.left.left hv.right.left
  have l := ht.countNat.ltNat hv.left.left.ordLo.countNat
  have z := hv.left.left.ordHi.countNat.ltNat ht.countNat
  apply (src.ite (hr.ite l z) (PT.const ht.input [false])).eq
  intro i
  simp only [← apply_ite (fun b => [b]), List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [onSide_iff]
  cases r i <;> simp [ScalePT.bit_true]

def Factors (R : ι → ℕ) (x : ι → Tape) (l : ι → ℕ) (f : ι → ℕ → ℕ → ℚ) : Prop :=
  ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j w : κ → ℕ),
    (∀ i, j i < l (ix i)) → PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => ticks (j i)) → PT (R ∘ ix) y (fun i => ticks (w i)) →

    PT (R ∘ ix) y (fun i => ratField (f (ix i) (j i) (w i)))

theorem Factors.pull {κ : Type} (hf : Factors R x l f) (ix : κ → ι) :
    Factors (R ∘ ix) (x ∘ ix) (l ∘ ix) (f ∘ ix) :=
  fun j _ _ _ => hf (ix ∘ j) _ _ _

theorem Prepared.nearBatch
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hr : PT R x (fun i => [r i]))
    (ha : PT R x (fun i => ticks (a i))) (hN : PT R x (fun i => ticks (l i)))
    (hf : Factors R x l f) :
    Prepared R x (label) (fun i => Automaton.nearBatch (t i) (h i) (r i)
      (Finset.range (l i)) (fun _ => a i) (fun j => j+1) (f i)) := by
  apply Prepared.seek hr
  · intro κ ix y v hy hv
    exact side_pt (hy.comp (ht.pull ix)) (hy.comp (hh.pull ix)) (hy.comp (hr.pull ix)) hv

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
  have hz := threshold_pt hh' (old.comp (ha.pull r)) (succ w.left).countNat
  have gate := markGate_pt (old.comp (hk.pull r)) hh' hz hv'
  have value := hf r _ j _ hj old w.left (cut_pt hh' hz hv')
  let term := fun i u =>
    terminal (h (ix i)) (threshold (h (ix i)) (a (ix i)) (u+1)) (f (ix i) u) (v i)
  have htape := (gate.ite value (PT.const gate.input (ratField 1))).eq
    (z := fun s => ratField (term (p s) (j s))) (fun s => by
      dsimp only [r,Function.comp_apply,term,terminal]
      split <;> rfl)
  exact (js.prodMapRat term htape).eq (fun i => by
    rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range])

end IntervalSums.Machine.Single
