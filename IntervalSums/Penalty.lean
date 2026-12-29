/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import IntervalSums.Shift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing one shift for the entire objective

We average over the same finite set of shifts for all addresses. The result
selects a single shift for an arbitrary signed objective, including zero total
weight. There is no assumption of independence between its addresses.
-/
namespace IntervalSums
open Finset
noncomputable section

variable {D : Type} [Fintype D]

def budget (H K : ℕ) (h r : D → ℕ) (w : D → ℝ) (q : ℝ) : ℝ :=
  ∑ d, |w d| * Shift.penalty H (h d) K (r d) q

theorem budget_nonneg (H K : ℕ) (h r : D → ℕ) (w : D → ℝ) {q : ℝ} (hq : 0 < q) :
    0 ≤ budget H K h r w q :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Shift.penalty_nonneg _ _ _ _ hq)

theorem sum_budget_le (H K : ℕ) (h r : D → ℕ) (w : D → ℝ) {q : ℝ} (hq : 0 < q) :
    (∑ c ∈ range (2 ^ H), budget H K h (fun d => r d + c) w q) ≤
      (2 : ℝ) ^ H * (324 / q * mass w) := by
  unfold budget mass
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro d _
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (Shift.sum_penalty_le H (h d) K (r d) hq)
    (abs_nonneg (w d))).trans
  exact le_of_eq (by ring)

theorem good_shift (H K : ℕ) (h r : D → ℕ) (w : D → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ c < 2 ^ H, budget H K h (fun d => r d + c) w q ≤ 324 / q * mass w := by
  by_contra! hbad
  have hh : (2 : ℕ)^H > 0 := by positivity
  have strict := Finset.sum_lt_sum_of_nonempty
    (s := range (2 ^ H)) (f := fun _ => 324 / q * mass w)
    (g := fun c => budget H K h (fun d => r d + c) w q)
    ⟨0, mem_range.mpr hh⟩ (fun c hc => hbad c (mem_range.mp hc))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at strict
  exact (not_lt.mpr (sum_budget_le H K h r w hq)) strict

/-- The three sources of error have different quantifiers. Numerical
preprocessing is pointwise, meeting errors depend on the directional
records, and moving marks to cell boundaries is charged in aggregate. -/
theorem objective_sandwich {n : ℕ} {A : Type}
    (c : Fin n → A → ℝ) (w : D → ℝ) (x : Word n A)
    (v checked full rounded : D → ℝ) (H K : ℕ) (h r : D → ℕ) (q ε : ℝ)
    (numerical : ∀ d, |v d - checked d| ≤ 3 * ε / 16)
    (meetings : ∀ d, |checked d - full d| ≤ Shift.penalty H (h d) K (r d) q)
    (rounding : (∑ d, |w d| * |full d - rounded d|) ≤ 57600 / q * mass w) :
    |objective c w x v - objective c w x rounded| ≤
      budget H K h r w q + (3 * ε / 16 + 57600 / q) * mass w := by
  have hn : |objective c w x v - objective c w x checked| ≤ 3 * ε / 16 * mass w := by
    apply (objective_dist c w x v checked).trans
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_comm (3 * ε / 16)]
    exact mul_le_mul_of_nonneg_left (numerical d) (abs_nonneg _)
  have hm : |objective c w x checked - objective c w x full| ≤ budget H K h r w q := by
    apply (objective_dist c w x checked full).trans
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (meetings d) (abs_nonneg _)
  have hr := (objective_dist c w x full rounded).trans rounding
  rw [abs_le] at hn hm hr ⊢
  constructor <;> linarith

/-- Compare a maximizing tree against the single good shift of a competing word. -/
theorem penalized_comparison {f g f' g' P P' W q ε : ℝ}
    (hW : 0 ≤ W) (he : 0 < ε) (hq : 2^19 ≤ q * ε)
    (out : |f - g| ≤ P + (3 * ε / 16 + 57600 / q) * W)
    (other : |f' - g'| ≤ P' + (3 * ε / 16 + 57600 / q) * W)
    (good : P' ≤ 324 / q * W)
    (best : g' - P' ≤ g - P) :
    f' - ε * W ≤ f := by
  have hpos : 0 < q := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h he.le]
  have small : 115848 / q ≤ 5 * ε / 8 := by
    rw [div_le_iff₀ hpos]
    linarith
  have loss := mul_le_mul_of_nonneg_right small hW
  rw [abs_le] at out other
  simp only [div_eq_mul_inv] at *
  linarith

end
end IntervalSums
