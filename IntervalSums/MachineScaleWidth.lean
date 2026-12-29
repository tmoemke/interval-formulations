/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleOrder
public import IntervalSums.MachineDotWidth
public import IntervalSums.MachineRatPTDiv

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width of every partial scale transformation

The accumulator retains the head of the processed suffix and its compressed
value. Bounding the sum of their widths accounts for each ratio of adjacent
entries without a uniform bound on the magnitude of the original scales.
-/
namespace IntervalSums.Machine.ScalePT
open Dot Scale.Rational

theorem width_inv (a : ℚ) : width a⁻¹ = width a := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : a.num ≠ 0 := fun h => ha (Rat.num_eq_zero.mp h)
  unfold width
  rw [Rat.num_inv,Rat.den_inv_of_ne_zero ha]
  rcases lt_or_gt_of_ne hn with h | h
  · simp [Int.sign_eq_neg_one_of_neg h,max_comm]
  · simp [Int.sign_eq_one_of_pos h,max_comm]

theorem width_div (a b : ℚ) : width (a / b) ≤ width a + width b := by
  rw [div_eq_mul_inv,← width_inv b]
  exact width_mul _ _

theorem width_min (a b : ℚ) : width (min a b) ≤ width a + width b := by
  rcases min_choice a b with h | h <;> rw [h] <;> omega

theorem width_max (a b : ℚ) : width (max a b) ≤ width a + width b := by
  rcases max_choice a b with h | h <;> rw [h] <;> omega

theorem width_base (x s : ℚ) : width (min 1 (x / s)) ≤ 1 + width x + width s := by
  have h := width_min 1 (x / s)
  rw [show width 1 = 1 from rfl] at h
  have := width_div x s
  omega

theorem width_step (r x s t z : ℚ) :
    width (max (min 1 (x / s)) (min r (t / s) * z)) ≤
      1 + width x + width r + 2 * width s + width t + width z := by
  have := width_max (min 1 (x / s)) (min r (t / s) * z)
  have := width_base x s
  have := width_mul (min r (t / s)) z
  have := width_min r (t / s)
  have := width_div t s
  omega

theorem width_compress (r x : ℚ) (l : List ℚ) :
    width (compress r x l) + width (l.headD 0) ≤
      2 * (table ratField l).length +
        ((ratField r).length + (ratField x).length + 1) * l.length + 2 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons s l ih =>
    rw [table_cons,Frame.length_encode,List.length_cons,Nat.mul_succ]
    have := encoded_lower r
    have := encoded_lower x
    have := encoded_lower s
    cases l with
    | nil =>
      simp only [compress,List.headD_cons]
      have := width_base x s
      omega
    | cons t l =>
      rw [compress,List.headD_cons]
      rw [List.headD_cons] at ih
      have := width_step r x s t (compress r x (t :: l))
      omega

end IntervalSums.Machine.ScalePT
