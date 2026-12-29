/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleNear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Clipped and neighboring block plans -/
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

open Comparison.Pivot.Band Anchor.Subdivision.Slice.Rational
open Words.Dimensions Words.Threshold

variable {a h l o B : ι → ℕ} {r : (i : ι) → Fin (n i+1)}
    {p : (i : ι) → BlockPlan (n i)} {f : ι → ℕ → ℕ → ℚ}
    {g : (i : ι) → Sequences (a i) (B i) → ℚ}
    {u : (i : ι) → Sequences (a i) (B i) → ℕ → ℕ → ℚ}

theorem Ready.blockBatch (hk : PT R x (fun i => ticks (k i)))
    (hH : PT R x (fun i => ticks (H i))) (ht : PT R x (fun i => ticks (p i).cut.val))
    (hh : PT R x (fun i => ticks (p i).height)) (hs : PT R x (fun i => choice (p i).side))
    (ha : PT R x (fun i => ticks (a i))) (hN : PT R x (fun i => ticks (perfect (a i)).size))
    (hf : Factors R x (fun i => (perfect (a i)).size) f) :
    Ready R x (label) (fun i => (p i).batch (a i) (f i)) := by
  apply Ready.byOption (o := fun i => (p i).side) (f := fun _ => flag) hs
  · intro κ ix eq
    simp only [BlockPlan.batch,eq]
    unfold Ready test
    apply Prepared.markBatch (hk.pull ix) (ht.pull ix)
      ((minimum hh (succ hH)).pull ix) (ha.pull ix) (hN.pull ix) _ (hf.pull ix)

    intro κ' j y z _ hy hz
    have e := hy.comp ((tick_sub hh (succ hH)).powTwo.pull (ix ∘ j))
    exact ((succ hz).countNat.mulNat e).minNat (hy.comp (ha.powTwo.pull (ix ∘ j)))
  · intro κ ix t eq hr
    simp only [BlockPlan.batch,eq]
    exact Prepared.nearBatch (hk.pull ix) (ht.pull ix) (hh.pull ix) hr (ha.pull ix)
      (hN.pull ix) (hf.pull ix)

theorem Ready.descendantBatch
    (hk : PT R x (fun i => ticks (k i))) (hr : PT R x (fun i => ticks (r i).val))
    (hh : PT R x (fun i => ticks (h i))) (hl : PT R x (fun i => ticks (l i)))
    (ho : PT R x (fun i => field (o i))) (ha : PT R x (fun i => ticks (a i)))
    (hN : PT R x (fun i => ticks (perfect (a i)).size))
    (hf : Factors R x (fun i => (perfect (a i)).size) f) :
    Ready R x (label) (fun i => test (Automaton.descendantBatch (r i) (h i+l i)
      (Finset.range (perfect (a i)).size) (fun _ => l i) (fun _ => o i)
      (fun _ => a i) (fun j => j+1) (f i))) := by
  unfold Ready test Automaton.descendantBatch
  apply Prepared.markBatch hk hr (tick_add hh hl) (tick_add hl ha) hN _ hf
  intro κ ix y j _ hy hj
  exact (hy.comp ((ho.mulNat ha.powTwo).pull ix)).addNat (succ hj).countNat

end IntervalSums.Machine.Single
