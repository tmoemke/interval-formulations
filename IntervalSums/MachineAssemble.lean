/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineIdentity
public import IntervalSums.MachinePairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembling coefficients from a square block

One unary dimension followed by the entries suffices. Write the identity
block and the paired block in that order, each in row-major order. Both
blocks share the dimension header. The last pass moves the result to the
first tape and restores the external order of the fields.
-/
namespace IntervalSums.Machine.Assemble
open Fields Multitape SumProgram
open Lookup (cells)

def flush : Control Unit where
  enumerate _ := [()]
  complete _ := by simp
  instruction _ h := h.dst.map fun b => ((), ⟨.push b, .stay, .stay, .pop⟩)

theorem flush_run (u v : Tape) :
    flush.run v.length ((), streams u v) = some ((), streams (v.reverse ++ u) []) := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
    rw [List.reverse_cons, List.append_assoc, List.length_cons, Control.run]
    exact ih (b :: u)

def finish : Prog := ⟨Unit, flush, ()⟩

theorem finish_run (v : Tape) : Runs finish v.length [] v.reverse v [] := by
  have h := flush_run [] v.reverse
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  exact ⟨v.length, Nat.le_refl _, (), h, rfl⟩

def identity : Prog := ⟨Identity.State, Identity.machine, .start⟩

theorem identity_run (n : Nat) (xs : Tape) :
    Runs identity (Identity.steps n) (unary n ++ xs) [] xs
      (unary n ++ cells (Identity.diag n)).reverse := by
  have h := Identity.run n xs []
  rw [List.append_nil] at h
  exact ⟨_, Nat.le_refl _, Identity.State.done, h⟩

theorem size_lower (xs : List Rat) : 7 * xs.length ≤ (cells xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [show cells (x::xs) = ratField x ++ cells xs from List.flatMap_cons, List.length_cons,
      List.length_append, length_ratField, digits, digits]
    omega

theorem constants (xs : List Rat) (h : ∀ x ∈ xs, x = 0 ∨ x = 1) :
    (cells xs).length = 7 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show cells (x::xs) = ratField x ++ cells xs from List.flatMap_cons, List.length_cons,
      List.length_append, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      show (ratField x).length = 7 by rcases h x List.mem_cons_self with rfl | rfl <;> rfl]
    omega

theorem diag_length (n : Nat) : (cells (Identity.diag n)).length = 7 * n^2 := by
  rw [constants]
  · simp [Identity.diag, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.pow_two]
  · intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    split <;> simp


def program := SumProgram.seq (SumProgram.seq identity Pairs.program) finish
def source (n : Nat) (xs : List Rat) := unary n ++ cells xs
def output (n : Nat) (xs : List Rat) :=
  unary n ++ cells (Identity.diag n) ++ cells (Pairs.values xs)

theorem length (n : Nat) (xs : List Rat) (h : xs.length = n^2) :
    (output n xs).length ≤ 3*(source n xs).length := by
  have h₀ := size_lower xs
  simp only [source, output, List.length_append, length_unary, diag_length, Pairs.length]
  omega

theorem run (n : Nat) (xs : List Rat) (h : xs.length = n^2) :
    Runs program (8*(source n xs).length) (source n xs) [] (output n xs) [] := by
  have t := (identity_run n (cells xs)).seq
    (Pairs.prints xs (unary n ++ cells (Identity.diag n)).reverse)
  rw [← List.reverse_append] at t
  apply (t.seq (finish_run (output n xs))).mono
  have h₀ := size_lower xs
  simp only [Identity.steps, source, output, List.length_append, length_unary, diag_length,
    Pairs.length]
  omega

def Computes (p : Prog) (t : Nat) (x y : Tape) : Prop :=
  let tm := compile p.machine
  let init := setup (p.start, streams x [])
  ∃ k ≤ t, ∃ q, tm.Halts k init (setup (q, streams y [])) ∧
    ∀ j ≤ k, ∀ z, tm.run j init = some z → space z.2 ≤ x.length + 4 + 4*t

theorem realize {p : Prog} {t : Nat} {x y : Tape} (h : Runs p t x [] y []) :
    Computes p (2*t) x y := by
  obtain ⟨k, hk, q, hh⟩ := h.tapes
  refine ⟨k, hk, q, hh, ?_⟩
  intro j hj z hz
  have hs := (compile p.machine).run_space hz
  simp only [setup, streams, space, layout, span_strip, List.length_nil] at hs
  unfold space
  omega

theorem computes (n : Nat) (xs : List Rat) (h : xs.length = n^2) :
    Computes program (16*(source n xs).length) (source n xs) (output n xs) := by
  rw [show 16*(source n xs).length = 2*(8*(source n xs).length) by omega]
  exact realize (run n xs h)

end IntervalSums.Machine.Assemble
