/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor
public import IntervalSums.ComparisonQuantile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Estimated ranks from pivot positions

The estimate counts every mark at or below the cut, including ties.
This count is invariant under the change from in-order ranks to
preorder pivot names. Its weighted variation is bounded by the same
per-pivot mismatch charges used in the comparison analysis.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset
noncomputable section

variable {m : ℕ} {A : Type} [Fintype A]

def «prefix» (v : Fin m → ℝ) (r : ℝ) : ℝ :=
  ∑ i, if v i ≤ r then 1 else 0

theorem prefix_bound (α r : A → ℝ) (v w : Fin m → ℝ) :
    (∑ j, |α j| * |Band.prefix v (r j) - Band.prefix w (r j)|) ≤
      ∑ i, mismatch α r (v i) (w i) := by
  unfold mismatch
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [Band.prefix,Band.prefix,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hv : v i ≤ r j <;> by_cases hw : w i ≤ r j <;> simp [hv,hw]

def pivotEstimate (B : Marks.Block) (a : ℕ) (v : Fin m → ℝ) (r : ℝ) : ℝ :=
  (B.origin : ℝ) + Band.prefix v r * B.width / (2 : ℝ)^a

theorem perfect_prefix (a : ℕ) (v : ℕ → ℝ) (r : ℝ) :
    Band.prefix (fun i : Fin (perfect a).size => v ((perfect a).orderAt 0 i)) r =
      ∑ j ∈ range (2^a-1), if v j ≤ r then (1 : ℝ) else 0 := by
  rw [← perfect_size a,← Fin.sum_univ_eq_sum_range (fun j => if v j ≤ r then (1 : ℝ) else 0)]
  exact Equiv.sum_comp (rankEquiv (perfect a)) (fun j => if v j.val ≤ r then (1 : ℝ) else 0)

theorem estimate_eq (B : Marks.Block) (a : ℕ) (T : ℕ → ℝ) (cells : ℕ → Anchor.Cell) (x : ℕ) :
    Anchor.estimate B (2^a) T cells x = pivotEstimate B a
      (fun i : Fin (perfect a).size => (cells ((perfect a).orderAt 0 i)).lo) (T x) := by
  rw [Anchor.estimate,pivotEstimate,perfect_prefix a (fun j => (cells j).lo),
    Nat.cast_pow,Nat.cast_ofNat]

theorem estimate_diff (B : Marks.Block) (a : ℕ) (v w : Fin m → ℝ) (r : ℝ) :
    |pivotEstimate B a v r - pivotEstimate B a w r| =
      (B.width / (2 : ℝ)^a) * |Band.prefix v r - Band.prefix w r| := by
  have h : pivotEstimate B a v r - pivotEstimate B a w r =
      (B.width / (2 : ℝ)^a) * (Band.prefix v r - Band.prefix w r) := by
    unfold pivotEstimate
    ring
  rw [h,abs_mul,abs_of_nonneg (by positivity : 0 ≤ B.width / (2 : ℝ)^a)]

theorem estimate_bound (B : Marks.Block) (a : ℕ) (α r : A → ℝ) (v w : Fin m → ℝ) :
    (∑ j, |α j| * |pivotEstimate B a v (r j) - pivotEstimate B a w (r j)|) ≤
      (B.width / (2 : ℝ)^a) * ∑ i, mismatch α r (v i) (w i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prefix_bound α r v w) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [estimate_diff,mul_left_comm]

end
end IntervalSums.Comparison.Pivot.Band
