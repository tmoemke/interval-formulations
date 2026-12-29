/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing the integer moment with the square-root threshold
-/
namespace IntervalSums.Signed.Gram.Parameters
open Lower Mixed Upper

variable (p : Power) (n : ℕ) {Q : ℚ}

theorem local_case (hQ : 1 ≤ Q) (h : useLocal p n Q = true) :
    beta p.real n Q ≤ Real.sqrt Q := by
  have hp := zero_lt_one.trans_le hQ
  rw [useLocal,order_eq p n hp,decide_eq_true_iff] at h
  have hr : 0 < (Q:ℝ) := by exact_mod_cast hp
  have hm := (moment_bounds p.real n hr).2.1
  apply hm.trans
  rw [Real.le_sqrt (Nat.cast_nonneg _) hr.le]
  exact_mod_cast h

theorem coded_case (hQ : 1 ≤ Q) (h : useLocal p n Q = false) :
    logTwo (2 * (Q:ℝ)) ≤ 3 * rate p.real n Q := by
  have hp := zero_lt_one.trans_le hQ
  rw [useLocal,order_eq p n hp,decide_eq_false_iff_not] at h
  have hr : 0 < (Q:ℝ) := by exact_mod_cast hp
  have hs : (Q:ℝ) ≤ (moment p.real n Q : ℝ)^2 := by exact_mod_cast (lt_of_not_ge h).le
  have hu := (moment_bounds p.real n hr).2.2
  have hh := log_mono hr (hs.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2))
  rw [log_pow,Nat.cast_ofNat] at hh
  change logTwo Q ≤ 2 * rate p.real n Q at hh
  rw [log_mul (by norm_num) hr,log_two]
  linarith [rate_one p.real n hr]

end IntervalSums.Signed.Gram.Parameters

