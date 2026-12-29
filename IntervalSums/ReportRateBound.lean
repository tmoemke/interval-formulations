/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRateChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Charging the two independent expansions
The number of capacity records enters multiplicatively after raising
the resource bound to an arbitrary polynomial degree. The report
exponent is measured with the original reciprocal accuracy. -/
namespace IntervalSums.ReportRaw
open Machine Machine.VectorBudget CutSize CutLocal Lower Mixed Adaptive.Cap
noncomputable section

def bound {n : ℕ} (L : ℕ) (P : Config n) (Q t : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k * (200 * digits P.C * (1 + P.T/P.C))) *
    (L : ℝ) ^ ((6672*k : ℕ) * (Q * t))

variable {n L B : ℕ} {Q t : ℝ}

theorem alphabet_bound (hL : 2 ≤ L) (hn : n ≤ L) (hQ : 1 ≤ Q) (ht : 1 ≤ t)
    (hb : Digits L B Q t) :
    ((2 ^ B : ℕ) : ℝ) ≤ (L : ℝ) ^ (1666 * (Q * t)) := by
  have h := CutSize.states Unit hL hn hQ ht hb
  rw [card_state,Fintype.card_unit,pow_one,Nat.cast_one,one_mul] at h
  exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans h

private theorem combine (L a b : ℕ) {e : ℝ} (hL : 2 ≤ L) (he : 1 ≤ e)
    (ha : (a : ℝ) ≤ (L : ℝ) ^ (1666 * e)) :
    ((L + a + 2^b + 2 : ℕ) : ℝ) ≤ (2:ℝ)^b * (L:ℝ)^(1668 * e) := by
  let z := (L : ℝ) ^ (1666 * e)
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hz : (L:ℝ) ≤ z :=
    (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hz1 : 1 ≤ z := by linarith
  have hb : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have h1 := le_mul_of_one_le_left (show 0 ≤ z by linarith) hb
  have h2 := le_mul_of_one_le_right (show (0:ℝ) ≤ 2^b by positivity) hz1
  push_cast
  calc
    _ ≤ 4*((2:ℝ)^b * z) := by change (a:ℝ) ≤ z at ha; linarith
    _ ≤ (2:ℝ)^b * ((L:ℝ)^2 * z) := by
      rw [mul_left_comm ((2:ℝ)^b)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = (2:ℝ)^b * (L:ℝ)^((2:ℕ) + 1666*e) := by
      rw [Real.rpow_add (by linarith : (0:ℝ) < L),Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)) (by positivity)

theorem power_bound (P : Config n) (hL : 2 ≤ L) (hn : n ≤ L)
    {q f : ℝ} (hq : 1 ≤ q) (hf : 1 ≤ f) (hb : Digits L B q f)
    (hs : q * f ≤ 4 * (Q*t)) (k : ℕ) :
    (((L + 2^B + 2^bits P + 2)^k : ℕ) : ℝ) ≤ bound L P Q t k := by
  have h := combine L (2^B) (bits P) hL (one_le_mul_of_one_le_of_one_le hq hf)
    (alphabet_bound hL hn hq hf hb)
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) h k).trans
  rw [mul_pow,← pow_mul,← Real.rpow_mul_natCast (Nat.cast_nonneg _),bound]
  apply mul_le_mul
  · rw [Nat.mul_comm]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (bits_le P))
  · apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ L by omega))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) k)]
  · positivity
  · positivity

private theorem twice_term (q : ℕ) (hQ : 1 ≤ Q) :
    term 1 q (2 * Q) ≤ 2 * term 1 q Q := by
  have hh := log_one (show 2 ≤ 2 * Q by linarith)
  unfold term
  rw [Upper.log_mul (by norm_num : (0:ℝ) < 2) (by linarith : 0 < 2*Q),
    Upper.log_two,Nat.cast_one,mul_one,Upper.log_two]
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) q)]

theorem twice_factor (hL : 2 ≤ L) (r : Exponent) (hQ : 1 ≤ Q) :
    factor L 1 r (2*Q) ≤ 2 * factor L 1 r Q := by
  have h : logTwo L ≤ 2*logTwo L := by linarith [log_input hL]
  cases r with
  | one | finite =>
    simp only [factor,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min (twice_term _ hQ) h
  | infty => exact h

end
end IntervalSums.ReportRaw
