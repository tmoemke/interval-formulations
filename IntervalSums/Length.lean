/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TheoremTwo

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The lower bound when the length is free

A single exponential constant works against every fixed polynomial in
the length. The accuracy threshold can depend on the polynomial degree.
The hard family uses only linearly many queries, positions and arcs.
-/
namespace IntervalSums.Lower
open Mixed
noncomputable section

def capped (p : Exponent) (Q : ℝ) :=
  match p with
  | .one => min 1 Q
  | .finite u _ => min u Q
  | .infty => Q

theorem cap_range (p : Exponent) {Q : ℝ} (hQ : 1 ≤ Q) :
    1 ≤ capped p Q ∧ capped p Q ≤ Q := by
  cases p with
  | one => exact ⟨le_min le_rfl hQ,min_le_right ..⟩
  | finite _ h => exact ⟨le_min h.le hQ,min_le_right ..⟩
  | infty => exact ⟨hQ,le_rfl⟩

private theorem log2_bounds : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem length_choice (p : Exponent) {Q : ℝ} (hQ : 1 ≤ Q) :
    let s := capped p Q
    let n := ⌈Q * (2:ℝ)^s⌉₊
    Q ≤ n ∧ s ≤ beta p n Q ∧ Real.log (n:ℝ) ≤ 3 * Real.sqrt Q + s := by
  intro s n
  have hq : 0 < Q := by linarith
  have hs : 1 ≤ s := (cap_range p hQ).1
  have ha : Q ≤ Q * (2:ℝ)^s := le_mul_of_one_le_right hq.le
    (Real.one_le_rpow (by norm_num) (by linarith))
  have hb : Q * (2:ℝ)^s ≤ n := Nat.le_ceil _
  have hn := ha.trans hb
  refine ⟨hn,?_,?_⟩
  · have hc : (2:ℝ)^s ≤ 1 + n/Q := by
      apply le_add_of_nonneg_of_le zero_le_one
      rw [le_div_iff₀ hq,mul_comm]
      exact hb
    have hl := Real.log_le_log (by positivity) hc
    rw [Real.log_rpow (by norm_num)] at hl
    have hd : s ≤ logTwo (1+n/Q) := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl
    cases p with
    | one | finite => exact le_min (min_le_left ..) hd
    | infty => exact hd
  · have hc : (n:ℝ) ≤ 2 * (Q * (2:ℝ)^s) := by
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q*(2:ℝ)^s)).le.trans (by linarith)
    have hl := Real.log_le_log (hq.trans_le hn) hc
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hq.ne' (by positivity),
      Real.log_rpow (by norm_num)] at hl
    have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq)
    rw [Real.log_sqrt hq.le] at ht
    linarith [log2_bounds.2,Real.sqrt_nonneg Q,mul_le_of_le_one_right (show 0 ≤ s by linarith) log2_bounds.2]

private theorem absorb_degree {Q c s d : ℝ} (hd : 0 ≤ d) (hc : 0 < c)
    (hQ : 1 ≤ Q) (hs : 1 ≤ s) (hs' : s ≤ Q) (h₁ : (32*d/c)^2 ≤ Q)
    (h₂ : (Real.exp (4*d/c))^2 ≤ Q) :
    d * (3 * Real.sqrt Q + s) ≤ c/2 * Q * Real.log (2+s) := by
  have hq : 0 < Q := by linarith
  have hl := log2_bounds.1.trans (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith : 2 ≤ 2+s))
  have hdq := (div_le_iff₀ hc).mp ((Real.le_sqrt (by positivity) hq.le).mpr h₁)
  have he : 32*d * Real.sqrt Q ≤ c*Q :=
    (mul_le_mul_of_nonneg_right hdq (Real.sqrt_nonneg _)).trans_eq (by
      rw [mul_right_comm,Real.mul_self_sqrt hq.le,mul_comm])
  have ha := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ c*Q)
  have hpos := mul_pos hc hq
  rcases le_total s (Real.sqrt Q) with h|h
  · linarith [mul_le_mul_of_nonneg_left h hd]
  · have ht := Real.log_le_log (Real.exp_pos _) (((Real.le_sqrt
      (Real.exp_pos _).le hq.le).mpr h₂).trans (show Real.sqrt Q ≤ 2+s by linarith))
    rw [Real.log_exp,div_le_iff₀ hc] at ht
    linarith [mul_le_mul_of_nonneg_left hs' hd,mul_le_mul_of_nonneg_right ht hq.le]

/-- The lower half of Corollary 3, with an explicit length and with any
fixed power of that length absorbed into the lower bound. -/
theorem arbitrary_length :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ p : Exponent,
        let s := capped p Q
        let n := ⌈Q * (2:ℝ)^s⌉₊
        HardInstance p n (1/Q) ((n:ℝ)^d * 2^(c * Q * logTwo (2+s))) := by
  obtain ⟨c,t₀,hc,_,hmain⟩ := theorem_two
  refine ⟨c/2,by positivity,?_⟩
  intro d
  refine ⟨max 1 (max t₀ (max ((32*d/c)^2) ((Real.exp (4*d/c))^2))),le_max_left ..,?_⟩
  intro Q hQ p s n
  obtain ⟨hq,ht,h₁,h₂⟩ := (show 1 ≤ Q ∧ t₀ ≤ Q ∧ (32*d/c)^2 ≤ Q ∧
      (Real.exp (4*d/c))^2 ≤ Q by simpa only [max_le_iff] using hQ)
  have hq' : 0 < Q := by linarith
  obtain ⟨hs,hs'⟩ := cap_range p hq
  obtain ⟨hn,hb,hl⟩ := length_choice p hq
  have H := hmain p n (1/Q) (by positivity)
  dsimp only at H
  rw [one_div,one_div,inv_inv,min_eq_right hn] at H
  obtain ⟨m,M,A,E,hA,hv,hne,hD,hi,hL⟩ := H ht
  refine ⟨m,M,A,E,hA,hv,hne,hD,hi,?_⟩
  intro V I _ _ _ L h
  rw [one_div] at h
  apply le_trans _ (hL V I L h)
  have hn' : 0 < (n:ℝ) := hq'.trans_le hn
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_rpow (by norm_num),Real.log_rpow (by norm_num)]
  have he := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)).trans
    (absorb_degree (Nat.cast_nonneg d) hc hq hs hs' h₁ h₂)
  have ho : Real.log (2+s) ≤ Real.log (2+beta p n Q) :=
    Real.log_le_log (by linarith) (add_le_add le_rfl hb)
  have hf (a x : ℝ) : a * Q * logTwo x * Real.log 2 = a * Q * Real.log x := by
    unfold logTwo
    field_simp
  rw [hf,hf]
  exact (add_le_add he le_rfl).trans (by
    linarith [mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ c * Q)])

end
end IntervalSums.Lower
