/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleBasic
public import IntervalSums.MachineLPCatalog
public import IntervalSums.MachineOrdState

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The letter coordinates of the turn grammar -/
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

theorem Prepared.letter [∀ i, DecidableEq (A i)] {j : (i : ι) → Fin (n i) × A i}
    (ha : ∀ i, Function.Injective (ak i))
    (h : PT R x (fun i => pairKey Catalog.fin (ak i) (j i))) :
    Prepared R x (label) (fun i => Automaton.letter (j i)) := by
  apply Prepared.additive h.input
  intro κ ix y v hy hv
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  have hand := hy.comp (h.pull ix)
  unfold pairKey Catalog.fin at hand
  apply hv.left.right.left.byMove
  · intro κ' f hm
    exact (PT.const (hy.input.pull f) (ratField 0)).eq
      (fun z => by simp only [Function.comp_apply,emitAt,hm])
  · intro κ' f hm
    exact (PT.const (hy.input.pull f) (ratField 0)).eq
      (fun z => by simp only [Function.comp_apply,emitAt,hm])
  · intro κ' f hm
    exact (PT.const (hy.input.pull f) (ratField 0)).eq
      (fun z => by simp only [Function.comp_apply,emitAt,hm])
  · intro κ' f t a hm ht hv
    have same := (ht.finEq (hand.left.pull f)).decAnd
      (hv.stateEq (hand.right.pull f) (fun i => ha (ix (f i))))
    exact (same.decRat (a := fun _ => 1) (b := fun _ => 0)
      (PT.const ht.input _) (PT.const ht.input _)).eq
        (fun z => by simp only [Function.comp_apply,emitAt,hm])

end IntervalSums.Machine.Single
