/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGrammar
public import IntervalSums.GramMany

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Combining rational tests and bounding the size of the result
-/
namespace IntervalSums.Signed.Gram.Test
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton

variable {T J : Type} (a b : Test T) (x : Flow.Tree T)

def states := Fintype.card a.State
def eval := a.read.value x
def fixed (r : ℚ) : Test T := test (constant r)
def both := test (a.read.tensor b.read)
def minus := test ((constant 1).plus (a.read.scale (-1)))
def times (r : ℚ) := test (a.read.scale r)

@[simp] theorem eval_fixed (r : ℚ) : (fixed r).eval x = r := constant_value r x
@[simp] theorem eval_both : (a.both b).eval x = a.eval x * b.eval x :=
  tensor_value a.read b.read x
@[simp] theorem eval_times (r : ℚ) : (a.times r).eval x = r * a.eval x :=
  scale_value a.read r x
@[simp] theorem eval_minus : a.minus.eval x = 1 - a.eval x := by
  simp [eval, minus,test,plus_value,scale_value,sub_eq_add_neg]

@[simp] theorem states_fixed (r : ℚ) : (fixed (T:=T) r).states = 1 := Fintype.card_unit
@[simp] theorem states_both : (a.both b).states = a.states * b.states :=
  Fintype.card_prod _ _
@[simp] theorem states_times (r : ℚ) : (a.times r).states = a.states := rfl
@[simp] theorem states_minus : a.minus.states = 1 + a.states := by
  simp [minus,states,test]

variable [Fintype J] [DecidableEq J] (f : J → Test T)

def total : Test T := test (sumOf fun i => (f i).read)
@[simp] theorem eval_total : (total f).eval x = ∑ i, (f i).eval x :=
  sumOf_value (fun i => (f i).read) x
theorem states_total : (total f).states = ∑ i, (f i).states := Fintype.card_sigma
theorem states_total_le {b : ℕ} (h : ∀ i, (f i).states ≤ b) :
    (total f).states ≤ Fintype.card J * b := by
  rw [states_total]
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

end IntervalSums.Signed.Gram.Test

