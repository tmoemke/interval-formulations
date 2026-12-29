/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Length
public import IntervalSums.UpperParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rates for the length-independent and bounded-endpoint corollaries

The same split point works in both corollaries. Below it, the
anchor-count rate is already bounded by the length-independent one.
Above it, either target rate absorbs the uniform construction.
-/
namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

def freeRate (p : Exponent) (Q : ℝ) := logTwo (2 + capped p Q)

variable {n : ℕ} {p : Exponent} {Q : ℝ}

theorem freeRate_one (p : Exponent) (hQ : 1 ≤ Q) : 1 ≤ freeRate p Q :=
  log_two.symm.le.trans (log_mono (by norm_num)
    (le_add_of_nonneg_right (zero_le_one.trans (cap_range p hQ).1)))

theorem beta_capped (h : beta p n Q ≤ Q) : beta p n Q ≤ capped p Q := by
  cases p with
  | one | finite => exact le_min (min_le_left ..) h
  | infty => exact h

theorem small_rate (hQ : 1 ≤ Q) (h : beta p n Q ≤ Real.sqrt Q) :
    rate p n Q ≤ freeRate p Q := by
  have he : Real.sqrt Q ≤ Q := by
    exact (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hQ,
      by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hQ) hQ⟩)
  exact log_mono (add_pos_of_pos_of_nonneg (by norm_num)
    (beta_nonneg p n (zero_lt_one.trans_le hQ))) (add_le_add le_rfl (beta_capped (h.trans he)))

theorem large_capped (hQ : 1 ≤ Q) (h : Real.sqrt Q ≤ beta p n Q) :
    Real.sqrt Q ≤ capped p Q := by
  have he : Real.sqrt Q ≤ Q :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hQ,
      by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hQ) hQ⟩
  cases p with
  | one | finite => exact le_min (h.trans (min_le_left ..)) he
  | infty => exact he

theorem uniform_rate {s : ℝ} (hQ : 1 ≤ Q) (h : Real.sqrt Q ≤ s) :
    logTwo (2 + Q) ≤ 2 * logTwo (2 + s) ∧ logTwo (2*Q) ≤ 3 * logTwo (2 + s) := by
  have hp := Real.sqrt_nonneg Q |>.trans h
  have hs : Q ≤ s^2 := (Real.sq_sqrt (zero_le_one.trans hQ)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg Q) h _)
  have he := log_mono (by positivity : 0 < 2+Q)
    (show 2 + Q ≤ (2+s)^2 by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at he
  have hh : 1 ≤ logTwo (2+s) := log_two.symm.le.trans
    (log_mono (by norm_num) (le_add_of_nonneg_right hp))
  refine ⟨he,?_⟩
  rw [log_mul (by norm_num) (by linarith),log_two]
  linarith [log_mono (zero_lt_one.trans_le hQ) (by linarith : Q ≤ 2+Q)]

/-- The capped exponent in Theorem 1 and Corollary 6. -/
def cappedRate (p : Exponent) (n : ℕ) (Q : ℝ) := logTwo (2 + min (beta p n Q) Q)

theorem min_rate_le_capped (p : Exponent) (n : ℕ) (hQ : 1 ≤ Q) :
    min (rate p n Q) (freeRate p Q) ≤ cappedRate p n Q := by
  unfold cappedRate
  rcases le_total (beta p n Q) Q with h|h
  · rw [min_eq_left h]
    exact min_le_left ..
  rw [min_eq_right h]
  exact (min_le_right ..).trans (log_mono (by linarith [(cap_range p hQ).1])
    (add_le_add le_rfl (cap_range p hQ).2))

/-- For the actual printed LP and its operation count the cap can be
applied without changing the construction. When β exceeds Q, the excess
in the exponent costs at most four powers of the input size per unit
of the original degree. -/
theorem cap_budget (p : Exponent) {N : ℕ} (C : ℕ) (hN : 2 ≤ N) (hn : n ≤ N)
    (hQ : 1 ≤ Q) :
    (2:ℝ)^((C:ℝ) * (Q * rate p n Q)) * (N:ℝ)^C ≤
      (2:ℝ)^((C:ℝ) * (Q * cappedRate p n Q)) * (N:ℝ)^(5*C) := by
  unfold cappedRate
  have hn₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hq := zero_lt_one.trans_le hQ
  have hr : Q * rate p n Q ≤ Q * logTwo (2 + min (beta p n Q) Q) + 4 * logTwo N := by
    rcases le_total (beta p n Q) Q with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
    rw [min_eq_right h]
    have hb : beta p n Q ≤ 2 * logTwo N := by
      have hi : (n:ℝ) ≤ N := by exact_mod_cast hn
      have hl := log_mono (by positivity : 0 < (1:ℝ) + n/Q)
        (show (1:ℝ) + n/Q ≤ (N:ℝ)^2 by nlinarith [div_le_self (Nat.cast_nonneg n) hQ])
      rw [log_pow,Nat.cast_ofNat] at hl
      cases p with
      | one | finite => exact (min_le_right ..).trans hl
      | infty => exact hl
    have hp := hq.trans_le h
    have he : Q * (beta p n Q / Q) = beta p n Q := by field_simp
    have h₁ := (one_le_div hq).mpr h
    have h₂ := log_mono (by positivity : 0 < 2 + beta p n Q)
      (show 2 + beta p n Q ≤ (2 + Q) * (beta p n Q / Q) by linarith)
    rw [log_mul (by positivity) (by positivity)] at h₂
    unfold rate
    linarith [mul_le_mul_of_nonneg_left
      (h₂.trans (add_le_add le_rfl (log_bound (by positivity)))) hq.le]
  rw [← exp_log hpos,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg C)]

end
end IntervalSums.Upper
