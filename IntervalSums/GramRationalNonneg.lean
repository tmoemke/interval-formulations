/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGateOffer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Nonnegative padded readers and their use on a signed table
-/
namespace IntervalSums.Flow.TreeGram
open Finset

theorem Bit.nonneg {x : ℚ} (h : Bit x) : 0 ≤ x := by
  rcases h with rfl|rfl <;> norm_num

variable {T Q : Type} [Fintype Q] {A : Automaton T Q}

theorem Bits.run_nonneg (h : Bits A) (x : Tree T) (q : Q) : 0 ≤ A.run x q := by
  induction x generalizing q with
  | leaf => exact (h.leaf _ _).nonneg
  | unary _ _ ih =>
    rw [Automaton.run]
    exact sum_nonneg fun i _ => mul_nonneg (h.unary _ _ _).nonneg (ih i)
  | split _ _ _ ih jh =>
    rw [Automaton.run]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h.split _ _ _ _).nonneg (ih i)) (jh j)

theorem Bits.value_nonneg (h : Bits A) (x : Tree T) : 0 ≤ (A.value x : ℝ) := by
  apply Rat.cast_nonneg.mpr
  exact sum_nonneg fun i _ => mul_nonneg (h.final _).nonneg (h.run_nonneg x i)

end IntervalSums.Flow.TreeGram

namespace IntervalSums.Signed.Gram
variable {Ω T J : Type} {x : Ω → Flow.Tree T} {A : J → Test T} {f : Ω → ℝ}

theorem Offered.observable [Fintype Ω] (h : Offered x (fun _ => True) A f) :
    Observable (fun ω j => ((A j).read.value (x ω) : ℝ)) f := by
  obtain ⟨j,c,hc,he⟩ := h
  rw [funext fun ω => he ω trivial]
  exact (Observable.entry _ j).scale hc

end IntervalSums.Signed.Gram
