/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolveCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational weighted automata on flow trees

A transition is indexed by the tuple label and the parent automaton
state, followed by one state for each child, in order. A product
automaton sums over pairs of independent runs on the same input tree.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q R : Type}

structure Automaton (T Q : Type) where
  leaf : T → Q → ℚ
  unary : T → Q → Q → ℚ
  split : T → Q → Q → Q → ℚ
  final : Q → ℚ

namespace Automaton
variable (A : Automaton T Q) (B : Automaton T R)

/-- The transition weights of the product need only be read on demand. -/
def tensor : Automaton T (Q × R) where
  leaf t q := A.leaf t q.1 * B.leaf t q.2
  unary t q i := A.unary t q.1 i.1 * B.unary t q.2 i.2
  split t q i j := A.split t q.1 i.1 j.1 * B.split t q.2 i.2 j.2
  final q := A.final q.1 * B.final q.2

variable [Fintype Q] [Fintype R]

def run : Tree T → Q → ℚ
  | .leaf t, q => A.leaf t q
  | .unary t x, q => ∑ i, A.unary t q i * run x i
  | .split t x y, q => ∑ i, ∑ j, A.split t q i j * run x i * run y j

def value (x : Tree T) : ℚ := ∑ q, A.final q * A.run x q

theorem tensor_run (x : Tree T) (q : Q × R) :
    (A.tensor B).run x q = A.run x q.1 * B.run x q.2 := by
  induction x generalizing q with
  | leaf => rfl
  | unary t x ih =>
    rw [run,run,run,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ih]
    dsimp [tensor]
    ring
  | split t x y ih jh =>
    simp only [run,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [ih,jh]
    dsimp [tensor]
    ring

theorem tensor_value (x : Tree T) :
    (A.tensor B).value x = A.value x * B.value x := by
  rw [value,value,value,Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [tensor_run]
  dsimp [tensor]
  ring

end Automaton
end IntervalSums.Flow.TreeGram
