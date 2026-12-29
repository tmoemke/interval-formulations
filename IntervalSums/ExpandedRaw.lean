/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RawKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

namespace IntervalSums.Upper.RawKey
open Finset Mixed Lower
noncomputable section

private theorem expanded_bits (c : ℕ) {n N m P : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    (bits n m P (c*(m+1)^2) : ℝ) ≤
      ((c+100 : ℕ) : ℝ) * (logTwo N + overhead P m 6) := by
  have hs : 0 ≤ seeds P m := sum_nonneg fun _ _ => sq_nonneg _
  have hh : 0 ≤ headers P m := by unfold headers; positivity
  have hr : 0 ≤ raw P m := mul_nonneg (by positivity)
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P,
      Nat.cast_nonneg (α := ℝ) (Full.cap m)]))
  have he : ((m:ℝ)+1)^2 ≤ extras m 6 := by
    refine (pow_le_pow_right₀ (show (1:ℝ) ≤ m+1 by simp) (by decide : 2 ≤ 6)).trans ?_
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num))
  have hm : ((m:ℝ)+1)^2 ≤ logTwo N + overhead P m 6 := by
    unfold overhead
    linarith [input_log hn hN]
  have hb := bits_bound hn hN m P 0
  have ha (r : ℕ) : bits n m P r = r + bits n m P 0 := by unfold bits; omega
  rw [ha (c*(m+1)^2)]
  push_cast at hb ⊢
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg c)) ?_
  unfold overhead
  linarith [input_log hn hN, sq_nonneg ((m:ℝ)+1)]

theorem expanded (c : ℕ) {n N m P : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    (Nat.card (Eight n m P (c*(m+1)^2)) : ℝ) ≤
      (2:ℝ)^((((c+100)*8 : ℕ) : ℝ) * (logTwo N + overhead P m 6)) := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le (α := ℝ) |>.mpr (eight_count n m P (c*(m+1)^2))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm _ ((8:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (expanded_bits c hn hN) (by positivity)

end
end IntervalSums.Upper.RawKey
