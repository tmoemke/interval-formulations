/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTests
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite sums and products of rational tree automata
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset

variable {T J : Type} {S : J → Type} [DecidableEq J] (D : ∀ i, Automaton T (S i))

/-- The state remembers which summand is evaluated. -/
def sumOf : Automaton T (Σ i, S i) where
  leaf t q := (D q.fst).leaf t q.snd
  unary t q u := if h : u.fst = q.fst then (D q.fst).unary t q.snd (h ▸ u.snd) else 0
  split t q u v := if h : u.fst = q.fst then
    if g : v.fst = q.fst then (D q.fst).split t q.snd (h ▸ u.snd) (g ▸ v.snd) else 0
    else 0
  final q := (D q.fst).final q.snd

variable [Fintype J]

/-- Every factor runs on the same input tree. -/
def productOf : Automaton T (∀ i, S i) where
  leaf t q := ∏ i, (D i).leaf t (q i)
  unary t q u := ∏ i, (D i).unary t (q i) (u i)
  split t q u v := ∏ i, (D i).split t (q i) (u i) (v i)
  final q := ∏ i, (D i).final (q i)

variable [∀ i, Fintype (S i)]

theorem sumOf_run (x : Tree T) (q : Σ i, S i) :
    (sumOf D).run x q = (D q.fst).run x q.snd := by
  induction x generalizing q with
  | leaf => rfl
  | unary t x ih =>
    rw [run,Fintype.sum_sigma,run]
    rw [sum_eq_single_of_mem q.fst (mem_univ _)]
    · simp only [ih]
      simp [sumOf]
    intro i _ h
    simp [sumOf,h]

  | split t x y ih jh =>
    rw [run,Fintype.sum_sigma,run]
    rw [sum_eq_single_of_mem q.fst (mem_univ _)]
    · refine sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_sigma,sum_eq_single_of_mem q.fst (mem_univ _)]
      · simp only [ih,jh]
        simp [sumOf]
      intro i _ h
      simp [sumOf,h]
    intro i _ h
    simp [sumOf,h]

theorem sumOf_value (x : Tree T) : (sumOf D).value x = ∑ i, (D i).value x := by
  rw [value,Fintype.sum_sigma]
  simp only [sumOf_run]
  rfl

theorem productOf_run (x : Tree T) (q : ∀ i, S i) :
    (productOf D).run x q = ∏ i, (D i).run x (q i) := by
  induction x generalizing q with
  | leaf => rfl
  | unary t x ih =>
    rw [run]
    simp only [ih]
    simp only [productOf,run,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i j => (D i).unary t (q i) j * (D i).run x j)).symm
  | split t x y ih jh =>
    rw [run]
    simp only [ih,jh]
    simp only [productOf,run,← prod_mul_distrib]
    let f i u v := (D i).split t (q i) u v * (D i).run x u * (D i).run y v
    rw [Fintype.prod_sum (fun i u => ∑ v, f i u v)]
    exact sum_congr rfl fun u _ => (Fintype.prod_sum (fun i v => f i (u i) v)).symm

theorem productOf_value (x : Tree T) : (productOf D).value x = ∏ i, (D i).value x := by
  simp only [value,productOf_run]
  simp only [productOf,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (D i).final j * (D i).run x j)).symm

end IntervalSums.Flow.TreeGram.Automaton
