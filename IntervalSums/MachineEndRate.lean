/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndSwitch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The cost of using the ordinary printer with the adjusted parameters -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


def power (p : Power) (n K : ℕ) (Q : ℚ) : Power :=
  if change p n K Q then temporary p K Q else p

variable (p : Power) (n K : ℕ) {Q : ℚ}

theorem close_or_large :
    order (power p n K Q) n Q ≤ order p K Q + 1 ∨ Q ≤ (order p K Q:ℚ)^2 := by
  unfold power
  split
  · rename_i h
    exact .inl ((order_change p n K h).le.trans (Nat.le_succ _))
  rename_i h
  by_cases hq : (order p K Q:ℚ)^2 ≤ Q
  · left
    exact le_of_not_gt (fun hl => h (by simp [change,Parameters.useLocal,hq,hl]))
  exact .inr (le_of_not_ge hq)

theorem rate_le (hQ : 1 ≤ Q) :
    cappedRate (power p n K Q).real n Q ≤ 4 * cappedRate p.real K Q := by
  have hp := zero_lt_one.trans_le hQ
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hp
  have hb := beta_nonneg p.real K hq
  let z := power p n K Q
  have hz := le_min (beta_nonneg z.real n hq) hq.le
  unfold cappedRate
  rw [← show ((4:ℕ):ℝ) = 4 from by norm_num,← log_pow]
  apply log_mono (by positivity)
  rcases le_total (Q:ℝ) (beta p.real K Q) with hg|hg
  · rw [min_eq_right hg]
    exact (add_le_add le_rfl (min_le_right ..)).trans
      (le_self_pow₀ (by linarith : 1 ≤ (2:ℝ)+Q) (by decide))
  rw [min_eq_left hg]
  have hu : (order p K Q:ℝ) ≤ 2 + beta p.real K Q := by
    rw [order_eq _ _ hp]
    exact (moment_bounds p.real K hq).2.2
  have hbase : 2 + (order p K Q:ℝ)^2 ≤ (2 + beta p.real K Q)^4 := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
    have hf : 4 ≤ (2 + beta p.real K Q)^2 := by nlinarith
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    nlinarith
  apply le_trans _ hbase
  rcases close_or_large (Q := Q) p n K with hc|hc
  · have hl : beta z.real n Q ≤ order z n Q := by
      rw [order_eq _ _ hp]
      exact (moment_bounds z.real n hq).2.1
    have hc' : (order z n Q:ℝ) ≤ (order p K Q:ℝ)+1 := by exact_mod_cast hc
    have ho : (2:ℝ) ≤ order p K Q := by exact_mod_cast order_two (Q := Q) p K
    have ht := (min_le_left (beta z.real n Q) (Q:ℝ)).trans (hl.trans hc')
    change 2 + min (beta z.real n Q) _ ≤ _
    nlinarith
  have ht : (Q:ℝ) ≤ (order p K Q:ℝ)^2 := by exact_mod_cast hc
  exact add_le_add le_rfl ((min_le_right ..).trans ht)

theorem transfer (hQ : 1 ≤ Q) {N : ℕ} (hN : 1 ≤ N) (c : ℕ) :
    Candidates.cappedBound (power p n K Q).real n N Q c ≤
      Candidates.cappedBound p.real K N Q (4*c) := by
  unfold Candidates.cappedBound
  apply mul_le_mul _ (pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N)
    (show 5*c ≤ 5*(4*c) by omega)) (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_le p n K hQ)
    (zero_le_one.trans hq)) (Nat.cast_nonneg c)).trans_eq
  push_cast
  ring
end
end IntervalSums.Machine.GramLP.Endpoint
