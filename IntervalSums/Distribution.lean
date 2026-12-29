/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RankData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Distributions satisfying the shift inequalities

For a linear formulation the ranks can depend on the sampled tree, even
for a fixed address. The proof uses only masses of directional records.
-/
namespace IntervalSums
open Finset
noncomputable section

variable {Ω : Type} [Fintype Ω] {H h K : ℕ} (μ : Ω → ℝ) (r : Ω → ℕ)

def ShiftInequalities (H h K : ℕ) : Prop :=
  ∀ (right : Bool) (i : ℕ), i < K →
    (∑ ω, if Shift.Records H h K (r ω) right (i+1) then μ ω else 0) ≤ 1 / 2^i

theorem mean_charge {q : ℝ} (hq : 0 < q) (right : Bool)
    (hs : ShiftInequalities μ r H h K) :
    (∑ ω, μ ω * Shift.charge H h K (r ω) right q) ≤ 4 / q := by
  simp only [Shift.charge, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range K, Shift.factor i / q := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ = (∑ ω, if Shift.Records H h K (r ω) right (i+1) then μ ω else 0) *
            Shift.invRes q (i+1) := by
              rw [sum_mul]
              exact sum_congr rfl fun ω _ => by split <;> simp
        _ ≤ 1 / 2^i * Shift.invRes q (i+1) :=
          mul_le_mul_of_nonneg_right (hs right i (mem_range.mp hi))
            (by unfold Shift.invRes; positivity)
        _ = _ := by unfold Shift.invRes Shift.factor; ring
    _ ≤ 4 / q := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (Shift.sum_factor_le K) hq.le

theorem mean_penalty {q : ℝ} (hq : 0 < q) (hμ : ∑ ω, μ ω = 1)
    (hs : ShiftInequalities μ r H h K) :
    (∑ ω, μ ω * Shift.penalty H h K (r ω) q) ≤ 324 / q := by
  simp only [Shift.penalty, mul_left_comm _ (36:ℝ)]
  rw [← mul_sum]
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hμ]
  have hl := mean_charge μ r hq false hs
  have hr := mean_charge μ r hq true hs
  simp only [div_eq_mul_inv] at hl hr ⊢
  linarith

/-- Expected absolute error at an address of a distribution over arbitrary
checked trees. Neither uniform shifts nor a common underlying word are needed. -/
theorem mean_full_dist {n : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (R : Ω → RankData n H) (m : ℕ) (d : D)
    (hn : ∀ ω, 0 ≤ μ ω) (hμ : ∑ ω, μ ω = 1)
    (hs : ShiftInequalities μ (fun ω => (R ω).center P d)
      H (RankData.level P L d) (Full.cap m)) :
    (∑ ω, μ ω * |(R ω).checked P L d - (R ω).full P L m d|) ≤ 324 / 2^m := by
  apply le_trans _ (mean_penalty μ _ (by positivity) hμ hs)
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((R ω).full_dist P L m d) (hn ω)

end
end IntervalSums
