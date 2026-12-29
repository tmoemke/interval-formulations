/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous tests indexed by a finite set
-/
namespace IntervalSums.Signed.Gram.Test
open Finset Flow.TreeGram Flow.TreeGram.Automaton

variable {J T : Type} [Fintype J] [DecidableEq J] (f : J → Test T)

def allOf : Test T := test (productOf fun i => (f i).read)

theorem eval_all (x : Flow.Tree T) :
    (allOf f).eval x = ∏ i, (f i).eval x :=
  productOf_value (fun i => (f i).read) x

theorem states_all {b : ℕ} (h : ∀ i, (f i).states ≤ b) :
    (allOf f).states ≤ b^Fintype.card J := by
  change Fintype.card (∀ i, (f i).State) ≤ _
  rw [Fintype.card_pi]
  simpa using! (prod_le_prod' (s:=univ) (f:=fun i => (f i).states)
    (g:=fun _ => b) (fun i _ => h i))

theorem all_value {B : Type} [DecidableEq B] (x : Flow.Tree T) (a c : J → B)
    (hf : ∀ i, (f i).eval x = if a i = c i then 1 else 0) :
    (allOf f).eval x = if a = c then 1 else 0 := by
  rw [eval_all]
  simp only [hf,prod_ite_zero,prod_const_one,mem_univ,forall_const,← funext_iff]

omit [DecidableEq J] [Fintype J] in
private theorem signs_prod (s : Finset J) (g : J → ℚ) (hg : ∀ i, Bound 1 1 1 (g i)) :
    Bound 1 1 1 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Bound.unit (by decide) le_rfl
  | @insert a s ha ih => rw [prod_insert ha]; exact (hg a).sign_mul ih

theorem signs_all (h : ∀ i, Signs (f i)) : Signs (allOf f) :=
  ⟨fun _ _ => signs_prod _ _ (fun i => (h i).leaf _ _),
   fun _ _ _ => signs_prod _ _ (fun i => (h i).unary _ _ _),
   fun _ _ _ _ => signs_prod _ _ (fun i => (h i).split _ _ _ _),
   fun _ => signs_prod _ _ (fun i => (h i).final _)⟩

end IntervalSums.Signed.Gram.Test

