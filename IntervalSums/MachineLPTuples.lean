/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPExtra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Filtering legal turn productions

The tape keeps the original encodings of the successful candidates.
Their order and contents coincide with the dependent tuple list.
-/
namespace IntervalSums.Machine.LPPT

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

section
open Enumerate (Input)
open Enumerate.Turn

variable {n H D k : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {W : Decorated.Rules (Fin (2^k))}

theorem tuple_rows (judge : DecidablePred (Enumerate.Turn.legal (H:=H) (D:=D) P X δ W))
    (e : Candidate n H D k S A → Tape) (l : List (Candidate n H D k S A)) :
    table (fun t => e (eraseTuple t)) (l.filterMap (toTuple judge)) =
      table e (l.filter (fun v => ScalePT.bit (Enumerate.Turn.legal P X δ W v))) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filterMap_cons,List.filter_cons]
    by_cases h : Enumerate.Turn.legal P X δ W v
    · have h₁ := (ScalePT.bit_true _).mpr h
      rw [h₁,if_pos rfl]
      have h₂ := (toTuple_iff judge v ⟨(⟨v.1,h.1⟩,v.2),h.2⟩).mpr rfl
      rw [h₂]
      exact congrArg (Frame.encode (e v)) ih
    · have h₁ := (ScalePT.bit_false _).mpr h
      have h₂ : toTuple judge v = none := dif_neg h
      rw [h₁,if_neg (by decide),h₂]
      exact ih
end

open Enumerate (Input)
open OrdPT

variable {ι : Type} {R n H D k : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {d : ι → ℚ} {δ : ι → ℝ}
    {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {ss : (i : ι) → Input (S i)} {as : (i : ι) → Input (A i)}

theorem legal {v : (i : ι) → Enumerate.Turn.Candidate (n i) (H i) (D i) (k i) (S i) (A i)}
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hd : PT R x (fun i => ratField (d i))) (hδ : ∀ i, (d i : ℝ) = δ i)
    (hD : PT R x (fun i => field (D i))) (hk : PT R x (fun i => ticks (k i)))
    (hv : PT R x (fun i => candidate (e i) (f i) (v i))) :
    TestsPT R x (fun i => Enumerate.Turn.legal (P i) (X i) (δ i) (TurnRead.rules (k i)) (v i)) := by
  have g := extra hk hv
  unfold candidate pairKey at hv
  exact ((PT.ordRule he hf ht hx hd hD hv.left).andBit g).iffBit
    (fun i => by rw [hδ]; rfl)

theorem tuples_pt
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hd : PT R x (fun i => ratField (d i))) (hδ : ∀ i, (d i : ℝ) = δ i)
    (hD : PT R x (fun i => field (D i))) (hk : PT R x (fun i => ticks (k i)))
    (hp : ∀ i, 0 < D i)
    (judge : (i : ι) → DecidablePred (Enumerate.Turn.legal
      (H := H i) (D := D i) (P i) (X i) (δ i) (TurnRead.rules (k i))))
    (hc : PT R x (fun i => table (candidate (e i) (f i))
      (Enumerate.Turn.candidates (n i) (H i) (k i) (hp i) (ss i) (as i)).entries)) :
    PT R x (fun i => table (tuple (e i) (f i))
      (Enumerate.Turn.tuples (judge i) (hp i) (ss i) (as i)).entries) := by
  let l := fun i =>
    (Enumerate.Turn.candidates (n i) (H i) (k i) (hp i) (ss i) (as i)).entries
  let ix := fun j : StepIndex l => j.1
  have z := hc.localInput
  have test := legal (fun j => he (ix j)) (fun j => hf (ix j))
    (z.right.comp (ht.pull ix)) (z.right.comp (hx.pull ix))
    (z.right.comp (hd.pull ix)) (fun j => hδ (ix j))
    (z.right.comp (hD.pull ix)) (z.right.comp (hk.pull ix)) z.left
  exact (hc.filterRows _ test).eq (fun i => (tuple_rows (judge i) _ (l i)).symm)

end IntervalSums.Machine.LPPT
