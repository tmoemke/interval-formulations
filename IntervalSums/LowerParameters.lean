/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Lower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform choice of the lower-bound parameters

Here `q` is the minimum of the exponent and the natural logarithm of
`1+n/t`, with no truncation for infinity. The additive height and the
coefficient in the block count depend only on the absolute constants in
the matrix lower bound.
-/

namespace IntervalSums.Lower
open Mixed
noncomputable section

def depth (p : Exponent) (n : ℕ) (t : ℝ) : ℝ :=
  let l := Real.log (1 + n/t)
  match p with
  | .one => min 1 l
  | .finite u _ => min u l
  | .infty => l

theorem depth_properties (p : Exponent) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ depth p n t ∧ depth p n t ≤ Real.log (1 + n/t) ∧
    0 ≤ power p ∧ power p ≤ 1 ∧ depth p n t * power p ≤ 1 := by
  have hn := Real.log_nonneg (show (1:ℝ) ≤ 1 + n/t by
    exact le_add_of_nonneg_right (by positivity))
  cases p with
  | one =>
    simp only [depth,power,mul_one]
    exact ⟨le_min zero_le_one hn,min_le_right ..,zero_le_one,le_rfl,min_le_left ..⟩
  | finite u hu =>
    have hp := zero_lt_one.trans hu
    simp only [depth,power]
    refine ⟨le_min hp.le hn,min_le_right .., by positivity, (div_le_iff₀ hp).mpr ?_,?_⟩
    · simpa using hu.le
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hp, one_mul]
    exact min_le_left ..
  | infty => simp [depth,power,hn]

namespace Parameters

variable {n H H₀ k s a R A b : ℕ} {t ε C q : ℝ}

private theorem log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem height (h₀ : 4 ≤ H₀) (hH : H = H₀ + ⌊q/2⌋₊) (hq : 0 ≤ q) :
    4 ≤ H ∧ H₀ ≤ H ∧ 2+q ≤ 2*(H:ℝ) ∧ 2*(H:ℝ) ≤ 2*(H₀:ℝ)+q := by
  have ht := Nat.lt_floor_add_one (q/2)
  have hl := Nat.floor_le (show 0 ≤ q/2 by positivity)
  have hf : (4:ℝ) ≤ H₀ := by exact_mod_cast h₀
  refine ⟨by omega,by omega,?_,?_⟩ <;> rw [hH, Nat.cast_add] <;> linarith

theorem height_cost (p : Exponent) (h₀ : 4 ≤ H₀) (hH : H = H₀ + ⌊depth p n t / 2⌋₊)
    (ht : 0 < t) (hn : t ≤ n) :
    ((2 ^ H : ℕ) : ℝ) ^ 2 ≤ 2 ^ (2*H₀+1) * ((n:ℝ)/t) ∧
    ((2 ^ H : ℕ) : ℝ) ^ (2 * power p) ≤ 2 ^ (2*H₀+1) := by
  obtain ⟨hq,hl,hp,hp',hqp⟩ := depth_properties p n ht
  obtain ⟨_,_,_,hu⟩ := height h₀ hH hq
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have hd := (one_le_div ht).mpr hn
  push_cast
  constructor
  · rw [← pow_mul, ← Real.rpow_natCast]
    have he : (2:ℝ) ^ depth p n t ≤ 1 + n/t := by
      apply (Real.rpow_le_iff_le_log (by norm_num) (by positivity)).mpr
      exact (mul_le_of_le_one_right hq log_two).trans hl
    have hu' : ((H*2 : ℕ):ℝ) ≤ ((2*H₀ : ℕ):ℝ) + depth p n t := by push_cast; linarith
    apply (Real.rpow_le_rpow_of_exponent_le h2 hu').trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (by linarith)) (by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le h2
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu hp,
    mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) H₀)]

theorem choose_blocks (hC : 0 < C) (ht : 2 * C ≤ t) (hk : k = ⌊t/C⌋₊) :
    1 ≤ k ∧ C * k ≤ t ∧ t ≤ 2 * C * k := by
  have ht' : 0 < t := by linarith
  have hu : (k:ℝ) ≤ t/C := hk.symm ▸ Nat.floor_le (by positivity)
  have hl : t/C < (k:ℝ)+1 := hk.symm ▸ Nat.lt_floor_add_one _
  have hk' : (1:ℝ) ≤ k := by linarith [(le_div_iff₀ hC).mpr (show 2*C ≤ t from ht)]
  refine ⟨by exact_mod_cast hk',by linarith [(le_div_iff₀ hC).mp hu],?_⟩
  linarith [(div_lt_iff₀ hC).mp hl, mul_le_mul_of_nonneg_left hk' hC.le]

/-- The factor 2304 is 8 times 288, the loss from the two transfers. -/
def cost (b H₀ : ℕ) : ℝ := 2304 * b * 2 ^ (2*H₀+1)

theorem fits (p : Exponent) (h₀ : 4 ≤ H₀)
    (hH : H = H₀ + ⌊depth p n t / 2⌋₊) (hA : A = 2^H)
    (ht : 0 < t) (hn : t ≤ n) (hε : 0 ≤ ε) (he : t * ε ≤ 1)
    (hk : cost b H₀ * k ≤ t) (hR : R = b*k) :
    R * A^2 ≤ n ∧ 288 * ((R:ℝ) * ε * (A:ℝ) ^ (2 * power p)) ≤ 1/8 := by
  obtain ⟨h₁,h₂⟩ := height_cost p h₀ hH ht hn
  rw [← hA] at h₁ h₂
  have hr : 2304 * ((R:ℝ) * 2 ^ (2*H₀+1)) ≤ t := by
    rw [hR, Nat.cast_mul]
    unfold cost at hk
    linarith
  constructor
  · have hr' : (R:ℝ) * 2 ^ (2*H₀+1) ≤ t := by linarith
    have hn' : (R:ℝ) * (A:ℝ)^2 ≤ n := by
      apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg R)).trans
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (n:ℝ)/t)).trans
      rw [mul_div_cancel₀ _ ht.ne']
    exact_mod_cast hn'
  have ha := mul_le_mul_of_nonneg_right hr hε
  have hb' := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (R:ℝ) * ε)
  linarith

theorem absorb (h₀ : 4 ≤ H₀) (hlarge : 32 * (504 * (6:ℝ)^a)^4 ≤ H₀)
    (hH : H = H₀ + ⌊q/2⌋₊) (hq : 0 ≤ q) (hk : 1 ≤ k)
    (hs : (Real.sqrt H / 2)^k ≤ 504 * (s:ℝ) * 6^(a*k)) :
    (2+q)^k ≤ (s:ℝ)^4 := by
  obtain ⟨_,hH₀,hb,_⟩ := height h₀ hH hq
  let u := 504 * (6:ℝ)^a
  have h₁ : 32 * u^4 ≤ H := hlarge.trans (by exact_mod_cast hH₀)
  have he : u^4 * (2+q) ≤ (Real.sqrt H / 2)^4 := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ u^4)).trans
    rw [div_pow, show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt H),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) H)]
  have he' : (Real.sqrt H / 2)^k ≤ u^k * s := by
    apply hs.trans
    unfold u
    rw [pow_mul, mul_pow, mul_right_comm (504:ℝ) (s:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 504) hk
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (u^4)^k)
  calc
    _ = (u^4 * (2+q))^k := (mul_pow ..).symm
    _ ≤ ((Real.sqrt H / 2)^4)^k := pow_le_pow_left₀ (by positivity) he k
    _ = ((Real.sqrt H / 2)^k)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (u^k * s)^4 := pow_le_pow_left₀ (by positivity) he' 4
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]

theorem exponent (hC : 0 < C) (ht : 0 < t) (hk : t ≤ 2*C*k) (hq : 0 ≤ q)
    (hs : 0 < s) (hb : (2+q)^k ≤ (s:ℝ)^4) :
    (2:ℝ) ^ ((1 / (8*C)) * t * Real.log (2+q)) ≤ s := by
  have hl := Real.log_nonneg (show 1 ≤ 2+q by linarith)
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_pow, Real.log_pow] at he
  push_cast at he
  apply (Real.rpow_le_iff_le_log (by norm_num) (by positivity)).mpr
  apply (mul_le_of_le_one_right (by positivity) log_two).trans
  have hk' : (1 / (8*C)) * t ≤ k/4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [mul_le_mul_of_nonneg_right hk' hl]

end Parameters
end
end IntervalSums.Lower
