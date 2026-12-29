/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramAutomaton

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational tree automata for additive and constant observations

The two states of an additive observation give respectively one and
the accumulated observation. In the split rule, choosing a child to
supply the accumulated part avoids multiplying the two totals.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset

variable {T Q R : Type}

def constant (c : ℚ) : Automaton T Unit where
  leaf _ _ := 1
  unary _ _ _ := 1
  split _ _ _ _ := 1
  final _ := c

@[simp] theorem constant_run (c : ℚ) (x : Tree T) (q : Unit) : (constant c).run x q = 1 := by
  induction x <;> simp_all [run,constant]

@[simp] theorem constant_value (c : ℚ) (x : Tree T) : (constant c).value x = c := by
  simp only [value,constant_run]
  simp [constant]

def additive (f : T → ℚ) : Automaton T Bool where
  leaf t q := if q then f t else 1
  unary t q i := if i then (if q then 1 else 0) else if q then f t else 1
  split t q i j :=
    if i && j then 0 else
    if i || j then (if q then 1 else 0) else if q then f t else 1
  final q := if q then 1 else 0

def subtotal (f : T → ℚ) : Tree T → ℚ
  | .leaf t => f t
  | .unary t x => f t + subtotal f x
  | .split t x y => f t + (subtotal f x + subtotal f y)

theorem additive_run (f : T → ℚ) (x : Tree T) (q : Bool) :
    (additive f).run x q = if q then subtotal f x else 1 := by
  induction x generalizing q with
  | leaf => cases q <;> rfl
  | unary t x ih =>
    rw [run,Fintype.sum_bool,ih,ih]
    cases q <;> simp [additive,subtotal,add_comm]

  | split t x y ih jh =>
    rw [run]
    simp only [Fintype.sum_bool,ih,jh]
    cases q <;> simp [additive,subtotal]
    ring

@[simp] theorem additive_value (f : T → ℚ) (x : Tree T) :
    (additive f).value x = subtotal f x := by
  simp only [value,additive_run,Fintype.sum_bool]
  simp [additive]

theorem additive_total (f : T → ℚ) (x : Tree T) :
    ((additive f).value x : ℝ) = x.total (fun t => (f t : ℝ)) := by
  rw [additive_value]
  induction x <;> simp [subtotal,Tree.total, *]

theorem additive_total_eq (f : T → ℚ) (g : T → ℝ)
    (h : ∀ t, (f t : ℝ) = g t) (x : Tree T) :
    ((additive f).value x : ℝ) = x.total g := by
  rw [additive_total,funext h]

def occurrences [DecidableEq T] (t : T) : Automaton T Bool :=
  additive (fun u => if u = t then 1 else 0)

theorem occurrences_value [DecidableEq T] (t : T) (x : Tree T) :
    ((occurrences t).value x : ℝ) = x.count t := by
  unfold occurrences Tree.count
  exact additive_total_eq _ _ (by intro u; split <;> simp) _

variable (A : Automaton T Q) (B : Automaton T R)

def scale (a : ℚ) := { A with final := fun i => a * A.final i }

variable [Fintype Q] [Fintype R]

theorem scale_run (a : ℚ) (x : Tree T) (q : Q) :
    (A.scale a).run x q = A.run x q := by
  induction x generalizing q <;> simp only [run, *] <;> rfl


theorem scale_value (a : ℚ) (x : Tree T) :
    (A.scale a).value x = a * A.value x := by
  simp only [value,scale_run]
  simp only [scale,mul_sum,mul_assoc]

def plus : Automaton T (Q ⊕ R) where
  leaf t := Sum.elim (A.leaf t) (B.leaf t)
  unary t := fun
    | .inl a => Sum.elim (A.unary t a) (fun _ => 0)
    | .inr b => Sum.elim (fun _ => 0) (B.unary t b)
  split t := fun
    | .inl a => Sum.elim (fun i => Sum.elim (A.split t a i) (fun _ => 0)) (fun _ _ => 0)
    | .inr b => Sum.elim (fun _ _ => 0) (fun i => Sum.elim (fun _ => 0) (B.split t b i))
  final := Sum.elim A.final B.final

theorem plus_run (x : Tree T) (q : Q ⊕ R) :
    (A.plus B).run x q = Sum.elim (A.run x) (B.run x) q := by
  induction x generalizing q with
  | leaf => cases q <;> rfl
  | unary t x ih =>
    rw [run]
    cases q <;> simp only [Fintype.sum_sum_type,ih] <;> simp [plus,run]
  | split t x y ih jh =>
    rw [run]
    cases q <;> simp only [Fintype.sum_sum_type,ih,jh] <;> simp [plus,run]

theorem plus_value (x : Tree T) : (A.plus B).value x = A.value x + B.value x := by
  rw [value,Fintype.sum_sum_type]
  simp only [plus_run]
  rfl

end IntervalSums.Flow.TreeGram.Automaton
