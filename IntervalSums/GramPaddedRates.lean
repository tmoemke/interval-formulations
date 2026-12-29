/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPaddedSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Small-moment costs for the executable packet alphabet
-/
namespace IntervalSums.Signed.Gram
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n N e : ℕ} {Q : ℝ} (a : ℕ) (p : Exponent)

def frameCost (a e : ℕ) : ℝ :=
  (3584 * (80000000 * 2^(a+1)) + (1000 * 2^(a+1) + physicalConstant a)) * e

def localHeaderCost (a e : ℕ) : ℝ :=
  ↑(10000*(4*e) : ℕ) * (1 + (81000000 + (1+6*(6:ℝ))^6)*2^(a+1))

theorem FramePlan.small (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hb : beta p n Q ≤ Real.sqrt Q)
    (q : FramePlan n (height a Q) (moment p n Q) e) :
    (Nat.card q.Column : ℝ) ≤ (2:ℝ)^(frameCost a e * target p n N Q) := by
  have hh := (small_moment hQ hb).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hg := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(height a Q)) hr).trans
    (resolution_rate a p hn hN hQ)
  have hs := (seed_cost hh).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  apply (q.count_real (physical_target a p n hQ (family _))).trans
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (physical_seed_count _ _) (by positivity)) e).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [frameCost,mul_right_comm _ (e:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [add_mul,add_mul,mul_assoc (3584:ℝ),mul_assoc (80000000:ℝ),mul_assoc (1000:ℝ)]
  have hpc : 0 ≤ physicalConstant a := by
    unfold physicalConstant Allocation.price
    positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
    (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
      (mul_le_mul_of_nonneg_left (main_le p hn hN Q) hpc))

theorem small_header (e : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hb : beta p n Q ≤ Real.sqrt Q) :
    (Nat.card (FullKey n (height a Q) (moment p n Q) e) : ℝ) ≤
      (2:ℝ)^(localHeaderCost a e * target p n N Q) := by
  have hh := (small_moment hQ hb).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hg := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(height a Q)) hr).trans
    (resolution_rate a p hn hN hQ)
  have hc := (overhead_bound 6 hh).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hl : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  apply (ShortHeader.expanded (4*e) hn hN hh).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [localHeaderCost,mul_assoc _ _ (target p n N Q),add_mul,one_mul,mul_assoc _ _ (target p n N Q)]
  exact mul_le_mul_of_nonneg_left (add_le_add hl hc) (Nat.cast_nonneg _)

theorem enlarged_rate (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    (enlarged N Q : ℝ) ≤ (2:ℝ)^(8 * target p n N Q) := by
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hl : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (enlarged_le p n (hn.trans hN) hQ).trans
  rw [← exp_log hp,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [main_le p hn hN Q]

end
end IntervalSums.Signed.Gram
