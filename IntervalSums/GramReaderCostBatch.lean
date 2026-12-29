/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging the concrete frame and supplemental lists

A job is one tuple and header, with the selected script in the coded
case. The extra alphabet is listed once. Every invocation, every
candidate and every key comparison made by duplicate rejection is
charged. The ordering of the extra alphabet is immaterial.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Enumerate

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {n m M : ℕ} {J : Type} [Fintype J] (E : Type) [Fintype E]
    (F : J → FramePlan n m M 16)

def Generation (bound : ℕ) : Prop :=
  Nonempty (Flat E) ∧
  ∀ [_key : Flat E],
    let xs := Flat.elements E
    (∀ x, x ∈ xs) ∧ (∀ j, ∀ y, y ∈ (F j).candidates) ∧
      (∑ j, ((F j).candidates.length + (Flat.arrange (F j).candidates).2 + 1)) +
        (xs.length + (Flat.arrange xs).2 + 1) ≤ bound

theorem generation {w : ℕ} (h : Nat.card E ≤ w) :
    Generation E F (Candidates.batch (Nat.card J) (w + FramePlan.proposals m M 16)) := by
  refine ⟨⟨Flat.lift (Fintype.equivFin E) (Fintype.equivFin E).injective⟩,?_⟩
  intro key xs
  refine ⟨Flat.listed,fun j => (F j).listed,?_⟩
  exact Candidates.batch_charge (F := fun j => (F j).Column) xs (fun j => (F j).candidates)
    ((Flat.length _).trans_le (h.trans (Nat.le_add_right _ _)))
    (fun j => (F j).candidates_le.trans (Nat.le_add_left _ _))

end IntervalSums.Signed.Gram.ReaderCost
