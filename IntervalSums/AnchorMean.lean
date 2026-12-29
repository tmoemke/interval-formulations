/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow
public import IntervalSums.MixedNorm
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Averaging the errors of anchor descriptions

The shift bound enters twice. Sparsity of each query's error supplies
one factor of the interaction probability to the power P−1. The energy
estimate supplies the last factor. We sum the means before taking their
weighted norm. All exponents p between one and P, including nonintegral
values, are covered.
-/

namespace IntervalSums.Anchor
open Finset Flow Mixed
noncomputable section

variable {I A : Type} {P : ℕ}

theorem power_mean (hP : 0 < P) (s : Finset I) (w x : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) {r : ℝ} (hr : ∑ i ∈ s, w i ≤ r) :
    (∑ i ∈ s, w i * x i) ^ P ≤ r ^ (P-1) * ∑ i ∈ s, w i * x i ^ P := by
  let m := ∑ i ∈ s, w i
  have hm : 0 ≤ m := sum_nonneg hw
  have hr' : 0 ≤ r := hm.trans hr
  have ht := sum_nonneg (s := s) (f := fun i => w i * x i ^ P)
    fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _)
  rcases hm.eq_or_lt with he | hp
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp he.symm
    rw [sum_eq_zero (s := s) (f := fun i => w i * x i)
      (fun i hi => by simp only [hz i hi, zero_mul]), zero_pow hP.ne']
    exact mul_nonneg (pow_nonneg hr' _) ht
  have h1 : ∑ i ∈ s, w i / m = 1 := by rw [← sum_div]; exact div_self hp.ne'
  have hj := (convexOn_rpow (show 1 ≤ (P : ℝ) by exact_mod_cast hP)).map_sum_le
    (p := x) (t := s) (fun i hi => div_nonneg (hw i hi) hp.le) h1 hx
  simp only [smul_eq_mul, Real.rpow_natCast, div_mul_eq_mul_div, ← sum_div, div_pow] at hj
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hr _) ht)
  rw [div_le_iff₀ (pow_pos hp _)] at hj
  refine hj.trans_eq ?_
  rw [show m ^ P = m ^ (P-1) * m by rw [← pow_succ, Nat.sub_add_cancel hP]]
  field_simp

theorem sparse_mean (hP : 0 < P) (L : Law A) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) {r : ℝ}
    (hr : L.avg (fun x => if 0 < f x then 1 else 0) ≤ r) :
    (L.avg f) ^ P ≤ r ^ (P-1) * L.avg (fun x => f x ^ P) := by
  let w := fun i => L.weight i * (if 0 < f (L.draw i) then 1 else 0)
  have he (i) : w i * f (L.draw i) = L.weight i * f (L.draw i) ∧
      w i * f (L.draw i) ^ P = L.weight i * f (L.draw i) ^ P := by
    rcases (hf (L.draw i)).eq_or_lt with hz | hp
    · simp [← hz, zero_pow hP.ne']
    · simp [w, hp]
  have hw (i) : 0 ≤ w i := mul_nonneg (L.nonneg _) (by split <;> simp)
  have hb := power_mean hP univ w (fun i => f (L.draw i)) (fun i _ => hw i) (fun _ _ => hf _) hr
  simp only [(he _).1, (he _).2] at hb
  exact hb

variable [Fintype I] {μ x : I → ℝ}

theorem level (hP : 0 < P) (hμ : ∀ i, 0 ≤ μ i) (L : Law A) (e : I → A → ℝ)
    (he : ∀ i a, 0 ≤ e i a) {d b : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i, L.avg (fun a => if 0 < e i a then 1 else 0) ≤ 8 * d)
    (ht : ∑ i, μ i * L.avg (fun a => e i a ^ P) ≤ 16 * d * b ^ P) :
    ∑ i, μ i * (L.avg (e i)) ^ P ≤ (16 * d * b) ^ P := by
  calc
    _ ≤ ∑ i, μ i * ((16 * d) ^ (P-1) * L.avg (fun a => e i a ^ P)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sparse_mean hP L (e i) (he i) ((hs i).trans (by linarith))) (hμ i)
    _ = (16 * d) ^ (P-1) * ∑ i, μ i * L.avg (fun a => e i a ^ P) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ (16 * d) ^ (P-1) * (16 * d * b ^ P) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hP, mul_pow (16*d) b]

theorem sum_levels (hP : 0 < P) (hμ : ∀ i, 0 ≤ μ i) (s : Finset A)
    (b : A → ℝ) (hb : ∀ k, 0 < b k) (v : A → I → ℝ) (hv : ∀ k i, 0 ≤ v k i)
    (he : ∀ k ∈ s, ∑ i, μ i * v k i ^ P ≤ b k ^ P) :
    ∑ i, μ i * (∑ k ∈ s, v k i) ^ P ≤ (∑ k ∈ s, b k) ^ P := by
  let B := ∑ k ∈ s, b k
  have hB : 0 ≤ B := sum_nonneg fun k _ => (hb k).le
  have hh (i : I) := power_mean hP s b (fun k => v k i / b k) (fun k _ => (hb k).le)
    (fun k _ => div_nonneg (hv k i) (hb k).le) le_rfl
  simp only [mul_div_cancel₀ _ (hb _).ne', div_pow] at hh
  calc
    _ ≤ ∑ i, μ i * (B ^ (P-1) * ∑ k ∈ s, b k * (v k i ^ P / b k ^ P)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hμ i)
    _ = B ^ (P-1) * ∑ k ∈ s, b k * ((∑ i, μ i * v k i ^ P) / b k ^ P) := by
      simp only [mul_sum, sum_div]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ B ^ (P-1) * ∑ k ∈ s, b k := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
      refine sum_le_sum fun k hk => ?_
      have ht := div_le_one_of_le₀ (he k hk) (pow_nonneg (hb k).le P)
      exact mul_le_of_le_one_right (hb k).le ht
    _ = _ := by unfold B; rw [← pow_succ, Nat.sub_add_cancel hP]

theorem moment_lower (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 0 < p) (hP : p ≤ P)
    {b : ℝ} (hb : 0 ≤ b) (he : ∑ i, μ i * x i ^ P ≤ b ^ P) :
    ∑ i, μ i * x i ^ p ≤ b ^ p := by
  have hr : 1 ≤ (P : ℝ) / p := (one_le_div hp).mpr hP
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z ^ p) ^ ((P : ℝ) / p) = z ^ P := by
    rw [← Real.rpow_mul hz, mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  have hj := (convexOn_rpow hr).map_sum_le (p := fun i => x i ^ p) (t := univ)
    (fun i _ => hμ i) h1 (fun i _ => Real.rpow_nonneg (hx i) _)
  simp only [smul_eq_mul, hpow _ (hx _)] at hj
  apply (Real.rpow_le_rpow_iff (sum_nonneg fun i _ => mul_nonneg (hμ i)
    (Real.rpow_nonneg (hx i) _)) (Real.rpow_nonneg hb _) (lt_of_lt_of_le zero_lt_one hr)).mp
  rw [hpow _ hb]
  exact hj.trans he

variable [Nonempty I]

def AtMost (P : ℕ) : Exponent → Prop
  | .one => 1 ≤ P
  | .finite p _ => p ≤ P
  | .infty => False

theorem outer_of_moment (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hx : ∀ i, 0 ≤ x i) {p : Exponent} (hp : AtMost P p)
    {b : ℝ} (hb : 0 ≤ b) (he : ∑ i, μ i * x i ^ P ≤ b ^ P) :
    outer μ p x ≤ b := by
  cases p with
  | one =>
    change 1 ≤ P at hp
    simpa [outer] using moment_lower hμ h1 hx zero_lt_one
      (show (1 : ℝ) ≤ P by exact_mod_cast hp) hb he
  | finite p hp' =>
    have ht := moment_lower hμ h1 hx (zero_lt_one.trans hp') hp hb he
    rw [outer, one_div]
    refine (Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hμ i)
      (Real.rpow_nonneg (hx i) _)) ht (by positivity)).trans_eq ?_
    exact Real.rpow_rpow_inv hb (zero_lt_one.trans hp').ne'
  | infty => exact False.elim hp

def frequency (k : ℕ) : ℝ := 1 / 2 ^ k

def unitError (q : ℝ) (k : ℕ) : ℝ := 2 ^ (k / 2) / q

private def ratio (k : ℕ) := frequency k * 2 ^ (k / 2)

private theorem ratio_two (k : ℕ) : ratio (k+2) = ratio k / 2 := by
  unfold ratio frequency
  rw [show (k+2)/2 = k/2 + 1 by omega, pow_succ, pow_add]
  field_simp
  ring

private theorem series (K : ℕ) :
    (∑ k ∈ range K, ratio k) + 2 * (ratio K + ratio (K+1)) = 3 := by
  induction K with
  | zero => norm_num [ratio, frequency]
  | succ k ih =>
    rw [sum_range_succ, ratio_two k]
    linarith

theorem dyadic_sum (K : ℕ) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 < q) :
    (∑ k ∈ range K, c * frequency k * unitError q k) ≤ 3 * c / q := by
  have hn (k : ℕ) : 0 ≤ ratio k := by unfold ratio frequency; positivity
  have hs : ∑ k ∈ range K, ratio k ≤ 3 := by
    linarith [series K, hn K, hn (K+1)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hc) hq.le)
  rw [sum_mul, sum_div]
  exact sum_le_sum fun k _ => le_of_eq (by unfold ratio unitError; ring)

/-- Mean-error lemma. The hypotheses are the per-query shift probability
and the interaction energy summed over the increments at each height. -/
theorem mean (hP : 0 < P) (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    {p : Exponent} (hp : AtMost P p) (L : Law A) (K : ℕ) {q : ℝ} (hq : 0 < q)
    (e : ℕ → I → A → ℝ) (he : ∀ k i a, 0 ≤ e k i a)
    (hs : ∀ k ≤ K, ∀ i, L.avg (fun a => if 0 < e k i a then 1 else 0) ≤ 8 * frequency k)
    (ht : ∀ k ≤ K, ∑ i, μ i * L.avg (fun a => e k i a ^ P) ≤
      16 * frequency k * (128 * unitError q k) ^ P) :
    outer μ p (fun i => ∑ k ∈ range (K+1), L.avg (e k i)) ≤ 6144 / q := by
  let b := fun k => 16 * frequency k * (128 * unitError q k)
  have hb (k) : 0 < b k := by unfold b frequency unitError; positivity
  have hv (k i) := L.avg_nonneg (f := e k i) (fun _ _ => he _ _ _)
  have hm := sum_levels hP hμ (range (K+1)) b hb (fun k i => L.avg (e k i)) hv
    (fun k hk => level hP hμ L (e k) (he k) (by unfold frequency; positivity)
      (hs k (Nat.le_of_lt_succ (mem_range.mp hk))) (ht k (Nat.le_of_lt_succ (mem_range.mp hk))))
  refine (outer_of_moment hμ h1 (fun i => sum_nonneg fun k _ => hv k i) hp
    (sum_nonneg fun k _ => (hb k).le) hm).trans ?_
  have h := dyadic_sum (K+1) (show (0 : ℝ) ≤ 2048 by norm_num) hq
  rw [show (3 : ℝ) * 2048 = 6144 by norm_num] at h
  exact le_trans (sum_le_sum fun k _ => le_of_eq (by unfold b; ring)) h

omit [Fintype I] [Nonempty I] in
theorem physical_mean (L : Law A) (K : ℕ) {q : ℝ} (hq : 0 < q)
    (e : ℕ → A → ℝ) (he : ∀ k ≤ K, ∀ a, e k a ≤ 4 * unitError q k)
    (hs : ∀ k ≤ K, L.avg (fun a => if 0 < e k a then 1 else 0) ≤ 8 * frequency k) :
    (∑ k ∈ range (K+1), L.avg (e k)) ≤ 96 / q := by
  have h := dyadic_sum (K+1) (show (0 : ℝ) ≤ 32 by norm_num) hq
  rw [show (3 : ℝ) * 32 = 96 by norm_num] at h
  refine le_trans (sum_le_sum ?_) h
  intro k hk
  have hle := Nat.le_of_lt_succ (mem_range.mp hk)
  have ht := mul_le_mul_of_nonneg_right (hs k hle) (show 0 ≤ 4 * unitError q k by
    unfold unitError; positivity)
  have h' : L.avg (e k) ≤ L.avg (fun a => if 0 < e k a then 1 else 0) * (4 * unitError q k) := by
    rw [Law.avg, Law.avg, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (L.nonneg _)
    split
    · rw [one_mul]; exact he _ hle _
    · rw [zero_mul]; exact le_of_not_gt (by assumption)
  exact (h'.trans ht).trans_eq (by ring)

end
end IntervalSums.Anchor
