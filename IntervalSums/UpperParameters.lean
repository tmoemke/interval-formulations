/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TheoremTwo
public import IntervalSums.AnchorMean
public import IntervalSums.Full

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Parameters for the two upper-bound constructions

All logarithms in the size estimates are binary. The height `a` is
an adjustable absolute overhead in the initial dyadic resolution.
The bounds do not require `Q ≤ n`.
-/

namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

variable {x y Q : ℝ} {a n m : ℕ}

theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem log_mono (hx : 0 < x) (h : x ≤ y) : logTwo x ≤ logTwo y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) log_pos.le

theorem log_nonneg (hx : 1 ≤ x) : 0 ≤ logTwo x :=
  div_nonneg (Real.log_nonneg hx) log_pos.le

theorem log_bound (hx : 0 < x) : logTwo x ≤ 2*x := by
  rw [logTwo,div_le_iff₀ log_pos]
  linarith [Real.log_le_sub_one_of_pos hx,mul_le_mul_of_nonneg_left log_half hx.le]

theorem log_mul (hx : 0 < x) (hy : 0 < y) : logTwo (x*y) = logTwo x + logTwo y := by
  rw [logTwo,Real.log_mul hx.ne' hy.ne',add_div]; rfl

theorem log_pow (x : ℝ) (m : ℕ) : logTwo (x^m) = m * logTwo x := by
  rw [logTwo,logTwo,Real.log_pow,mul_div_assoc]

@[simp] theorem log_two : logTwo 2 = 1 := div_self log_pos.ne'

@[simp] theorem log_dyadic (m : ℕ) : logTwo (2^m) = m := by rw [log_pow,log_two,mul_one]

theorem exp_log (hx : 0 < x) : (2:ℝ) ^ logTwo x = x := by
  rw [Real.rpow_def_of_pos (by norm_num),logTwo,mul_div_cancel₀ _ log_pos.ne',Real.exp_log hx]

theorem clog_le (hn : 0 < n) : (Nat.clog 2 n : ℝ) ≤ logTwo n + 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) ≤ 2 ^ ⌈logTwo n⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (exp_log (by positivity : 0 < (n:ℝ))).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
  have hs : Nat.clog 2 n ≤ ⌈logTwo n⌉₊ :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by exact_mod_cast he)
  exact (Nat.cast_le.mpr hs).trans (Nat.ceil_lt_add_one (log_nonneg hn')).le

theorem polylog (b : ℕ) (hx : 1 ≤ x) :
    (1 + logTwo x)^b ≤ (1 + 2*(b:ℝ))^b * x := by
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simpa using hx
  have hp := zero_lt_one.trans_le hx
  have hb' : (0:ℝ) < b := by positivity
  let z := x^(1/(b:ℝ))
  have hz : 1 ≤ z := Real.one_le_rpow hx (by positivity)
  have he : z^b = x := by
    unfold z
    rw [← Real.rpow_mul_natCast hp.le,div_mul_cancel₀ _ hb'.ne',Real.rpow_one]
  have hl : logTwo x ≤ b * (2*z) := by
    calc
      _ = logTwo (z^b) := by rw [he]
      _ = _ := log_pow z b
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_bound (zero_lt_one.trans_le hz)) hb'.le
  have he' : 1 + logTwo x ≤ (1 + 2*(b:ℝ)) * z := by linarith
  apply (pow_le_pow_left₀ (by linarith [log_nonneg hx]) he' b).trans
  rw [mul_pow,he]

/-- Initial resolution q₀ = 2^m with m = a + ceiling(log₂ Q). -/
def height (a : ℕ) (Q : ℝ) := a + ⌈logTwo Q⌉₊

theorem height_bounds (a : ℕ) (hQ : 1 ≤ Q) :
    (2:ℝ)^a * Q ≤ 2^(height a Q) ∧ (2:ℝ)^(height a Q) ≤ 2^(a+1)*Q ∧
    (height a Q : ℝ) ≤ a + logTwo Q + 1 := by
  have h := Nat.ceil_lt_add_one (log_nonneg hQ)
  have hp := zero_lt_one.trans_le hQ
  rw [height,pow_add,Nat.cast_add]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),?_,by linarith⟩
  · rw [← Real.rpow_natCast]
    exact (exp_log hp).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (Nat.le_ceil _))
  rw [pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h.le).trans
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),exp_log hp,Real.rpow_one,mul_comm]

theorem cover (a : ℕ) (hQ : 1 ≤ Q) : Q ≤ (2:ℝ)^(height a Q) :=
  (le_mul_of_one_le_left (zero_le_one.trans hQ) (one_le_pow₀ (by norm_num))).trans
    (height_bounds a hQ).1

def moment (p : Exponent) (n : ℕ) (Q : ℝ) := max 2 ⌈beta p n Q⌉₊

def rate (p : Exponent) (n : ℕ) (Q : ℝ) := logTwo (2 + beta p n Q)

theorem beta_nonneg (p : Exponent) (n : ℕ) (hQ : 0 < Q) : 0 ≤ beta p n Q := by
  have h := log_nonneg (show (1:ℝ) ≤ 1 + n/Q by exact le_add_of_nonneg_right (by positivity))
  cases p with
  | one => exact le_min zero_le_one h
  | finite u hu => exact le_min (zero_le_one.trans hu.le) h
  | infty => exact h

theorem rate_one (p : Exponent) (n : ℕ) (hQ : 0 < Q) : 1 ≤ rate p n Q :=
  log_two.symm.le.trans (log_mono (by norm_num) (le_add_of_nonneg_right (beta_nonneg p n hQ)))

theorem moment_bounds (p : Exponent) (n : ℕ) (hQ : 0 < Q) :
    2 ≤ moment p n Q ∧ beta p n Q ≤ moment p n Q ∧
    (moment p n Q : ℝ) ≤ 2 + beta p n Q := by
  have hb := beta_nonneg p n hQ
  rw [moment,Nat.cast_max]
  push_cast
  exact ⟨le_max_left ..,(Nat.le_ceil _).trans (le_max_right ..),
    max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hb])⟩

/-- Either the moment controls the requested exponent, or all physical
cells can be bounded by the word length. -/
theorem parameter_split (p : Exponent) (n : ℕ) (hQ : 0 < Q) :
    Anchor.AtMost (moment p n Q) p ∨ (n:ℝ)/Q ≤ 2^(moment p n Q) := by
  have ⟨hP,hb,_⟩ := moment_bounds p n hQ
  have phys (h : beta p n Q = logTwo (1 + n/Q)) : (n:ℝ)/Q ≤ 2^(moment p n Q) := by
    rw [h] at hb
    rw [← Real.rpow_natCast]
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
    rw [exp_log (by positivity)]
    linarith
  cases p with
  | one => exact Or.inl (le_trans (by decide : 1 ≤ 2) hP)
  | finite u hu =>
    rcases min_choice u (logTwo (1 + n/Q)) with h|h
    · exact Or.inl (h.symm.le.trans hb)
    exact Or.inr (phys h)
  | infty => exact Or.inr (phys rfl)

theorem large_rate {p : Exponent} (hQ : 1 ≤ Q) (h : Real.sqrt Q ≤ beta p n Q) :
    logTwo Q ≤ 2 * rate p n Q := by
  have hs : Q ≤ (2 + beta p n Q)^2 := by
    exact (Real.sq_sqrt (zero_le_one.trans hQ)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have := log_mono (zero_lt_one.trans_le hQ) hs
  rw [log_pow,Nat.cast_ofNat] at this
  exact this

theorem small_moment {p : Exponent} (hQ : 1 ≤ Q) (h : beta p n Q ≤ Real.sqrt Q) :
    (moment p n Q : ℝ)^2 ≤ 9 * Q := by
  have hs : 1 ≤ Real.sqrt Q := by rw [Real.le_sqrt (by norm_num) (by linarith)]; simpa using hQ
  have hu := (moment_bounds p n (zero_lt_one.trans_le hQ)).2.2
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (moment p n Q))
    (show (moment p n Q : ℝ) ≤ 3 * Real.sqrt Q by linarith) 2
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hQ)] at he
  norm_num at he
  exact he

def D (P k : ℕ) := P + k + 6

theorem resolution_eq {k : ℕ} (hk : k < Full.cap m) :
    (Full.resolution m k : ℝ) = 2^m / 2^(k/2) := by
  unfold Full.resolution
  unfold Full.cap at hk
  push_cast
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]

theorem physical_mesh {P k : ℕ} {g : ℝ} (hQ : 1 ≤ Q) (hcover : Q ≤ 2^m)
    (hg : g ≤ (8:ℝ)*n) (hphys : (n:ℝ)/Q ≤ 2^P) (hk : k < Full.cap m)
    (hq : 2 ≤ Full.resolution m k) :
    g ≤ (Full.resolution m k : ℝ) ^ D P k := by
  have hp := zero_lt_one.trans_le hQ
  have hn := (div_le_iff₀ hp).mp hphys
  have hr : (2:ℝ) ≤ Full.resolution m k := by exact_mod_cast hq
  have hu : 3 + P + k/2 ≤ D P k - 1 := by unfold D; omega
  calc
    _ ≤ (8:ℝ) * n := hg
    _ ≤ 2^(3 + P + k/2) * (Full.resolution m k : ℝ) := by
      rw [resolution_eq hk,pow_add,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hcover (by positivity : 0 ≤ (2:ℝ)^P)]
    _ ≤ (Full.resolution m k : ℝ) ^ (D P k - 1) * Full.resolution m k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu).trans
        (pow_le_pow_left₀ (by norm_num) hr _)
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (by unfold D; omega)]

theorem accuracy {ε : ℝ} (hε : 0 < ε) (hQ : Q = 1/ε) (hq : 1 ≤ Q) (ha : 18 ≤ a) :
    (6144 + (4+288)*24 + 2*384) / (2:ℝ)^(height a Q) + 3*ε/8 ≤ ε := by
  have hu := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha) (zero_le_one.trans hq)).trans
    (height_bounds a hq).1
  rw [hQ,← mul_div_assoc,div_le_iff₀ hε,← hQ] at hu
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith

end
end IntervalSums.Upper
