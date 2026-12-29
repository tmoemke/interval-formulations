/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdReady

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Filtering legal scalar productions

The tape keeps the original encodings of the successful candidates.
Their order and contents coincide with the dependent tuple list.
-/
namespace IntervalSums.Machine.ScalarRaw

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

section
open Enumerate

variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {W : Decorated.Rules (Protocol.Tag n m)}

theorem tuple_rows (judge : DecidablePred (Enumerate.legal (H:=H) (D:=D) P X δ W))
    (e : Candidate n H D m S A → Tape) (l : List (Candidate n H D m S A)) :
    table (fun t => e (eraseTuple t)) (l.filterMap (toTuple judge)) =
      table e (l.filter (fun v => ScalePT.bit (Enumerate.legal P X δ W v))) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filterMap_cons,List.filter_cons]
    by_cases h : Enumerate.legal P X δ W v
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

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {W : (i : ι) → Decorated.Rules (Protocol.Tag (n i) (m i))}

theorem tuples_pt (h : PT R x (fun i => (p i).input)) (g : OrdPT.Checks R x W)
    (hD : ∀ i, 0 < Enumerate.bits (p i).ε)
    (judge : (i : ι) → DecidablePred (Enumerate.legal
      (H := (p i).cache.height) (D := Enumerate.bits (p i).ε)
      (p i).P (p i).units ((((p i).ε/2/8):ℚ):ℝ) (W i)))
    (ht : PT R x (fun i => table (Catalog.candidate (p i).sk (p i).ak)
      (Enumerate.candidates (n i) (p i).cache.height (m i) (hD i) (p i).ss (p i).aa).entries)) :
    PT R x (fun i => table (fun t => Catalog.candidate (p i).sk (p i).ak (Enumerate.eraseTuple t))
      (Enumerate.tuples (judge i) (hD i) (p i).ss (p i).aa).entries) := by
  let l := fun i =>
    (Enumerate.candidates (n i) (p i).cache.height (m i) (hD i) (p i).ss (p i).aa).entries
  let ix := fun j : StepIndex l => j.1
  have z := ht.localInput
  have test := legal (z.right.comp (h.pull ix)) ((g.pull ix).comp z.right) z.left
  exact (ht.filterRows _ test).eq (fun i => (tuple_rows (judge i) _ (l i)).symm)

end IntervalSums.Machine.ScalarRaw
