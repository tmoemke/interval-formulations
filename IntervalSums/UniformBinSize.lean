/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinJoint
public import IntervalSums.UpperUniform

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting simultaneous endpoint probes

A cubic polynomial in the height suffices for the number of ordered
endpoint slots. The search cost per slot is quadratic in the logarithm
of the comparison parameter. The common seed is counted once.
-/
namespace IntervalSums.Upper.Uniform
open Finset Classical Comparison Lower Mixed
noncomputable section

def bits (U R b : ℕ) :=
  3584 * (Nat.clog 2 U)^2 + (4608 * Nat.clog 2 U + 11) * Nat.clog 2 (R+1) * b

theorem column_card {U : ℕ} (hU : 0 < U) (hu : 1 < U) (R : ℕ)
    (B C : Type) [Fintype B] [Fintype C] :
    Fintype.card (Column hU R B C) ≤ 2^bits U R (Fintype.card B) * Fintype.card C := by
  letI : Fact (prime U hU).Prime := ⟨(prime_spec hU).1⟩
  have hs : Fintype.card (Seed U hU) ≤ 2^(3584 * (Nat.clog 2 U)^2) :=
    tape_card hu (prime_spec hU).2.2
  rw [Fintype.card_prod,Fintype.card_prod,← Nat.mul_assoc,bits,
    pow_add, pow_mul _ ((4608 * Nat.clog 2 U + 11) * Nat.clog 2 (R+1))]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hs ?_)
  rw [Fintype.card_fun]
  exact Nat.pow_le_pow_left (Script.card U R) _

def scale (n m : ℕ) := 2^m * U₀ n

def digits (n : ℕ) := Nat.clog 2 (n+2)

theorem scale_ge (n m : ℕ) : digits n + 10 ≤ scale n m :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem scale_gt (n m : ℕ) : 1 < scale n m := by
  have := scale_ge n m
  omega

theorem digits_spec (n : ℕ) : n+2 ≤ 2^digits n :=
  Nat.le_pow_clog (by decide) _

private theorem scale_log {U : ℕ} {a : ℝ}
    (hu : 1 < U) (hu' : (U:ℝ) ≤ a^2) :
    (Nat.clog 2 U:ℝ) ≤ 2 * (1 + logTwo a) := by
  apply (clog_le (by omega : 0 < U)).trans
  have hu₀ : (0:ℝ) < U := by positivity
  have h := log_mono hu₀ hu'
  rw [log_pow,Nat.cast_ofNat] at h
  linarith

private theorem arithmetic (c a m t r b : ℝ)
    (hc : 0 ≤ c) (ha : 1 ≤ a) (hm : 0 ≤ m) (hm' : m+1 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 2*a) (hr : 0 ≤ r) (hr' : r ≤ 3*a)
    (hb : 0 ≤ b) (hb' : b ≤ c*(m+1)^3) :
    3584*t^2 + (4608*t+11)*r*b ≤ (14336+27681*c)*a^5 := by
  have hm'' := pow_le_pow_left₀ (by linarith : 0 ≤ m+1) hm' 3
  have ht'' : 4608*t+11 ≤ 9227*a := by linarith
  have H := mul_le_mul (mul_le_mul ht'' hr' hr (by positivity))
    (hb'.trans (mul_le_mul_of_nonneg_left hm'' hc)) hb (by positivity)
  have ht₂ := pow_le_pow_left₀ ht ht' 2
  have ha₂ := pow_le_pow_right₀ ha (by decide : 2 ≤ 5)
  linarith

def cost (c : ℕ) : ℝ := (14336+27681*c) * 11^5

theorem bits_le {n m c R b : ℕ} (hr : R ≤ scale n m)
    (hb : b ≤ c*(m+1)^3) :
    (bits (scale n m) R b : ℝ) ≤ cost c * ((2:ℝ)^m + U₀ n) := by
  let a := (2:ℝ)^m + U₀ n
  have ha : 1 ≤ a := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hm : (m:ℝ)+1 ≤ 1 + logTwo a := by
    have := log_mono (by positivity : 0 < (2:ℝ)^m)
      (show (2:ℝ)^m ≤ a from le_add_of_nonneg_right (Nat.cast_nonneg _))
    rw [log_dyadic] at this
    linarith
  have hl := log_nonneg ha
  have hu := scale_gt n m
  have ht : (Nat.clog 2 (scale n m):ℝ) ≤ 2*(1+logTwo a) := by
    apply scale_log hu
    unfold scale a
    push_cast
    nlinarith [sq_nonneg ((2:ℝ)^m),sq_nonneg (U₀ n:ℝ)]
  have hr' : (Nat.clog 2 (R+1):ℝ) ≤ 3*(1+logTwo a) := by
    have hc : Nat.clog 2 (R+1) ≤ Nat.clog 2 (scale n m)+1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have := Nat.le_pow_clog (by decide : 1 < 2) (scale n m)
      omega
    have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at this
    linarith
  unfold bits
  push_cast
  refine (arithmetic _ _ _ _ _ _ (Nat.cast_nonneg (α := ℝ) c) (by linarith)
    (Nat.cast_nonneg _) hm (Nat.cast_nonneg _) ht (Nat.cast_nonneg _) hr'
    (Nat.cast_nonneg _) (by exact_mod_cast hb)).trans ?_
  have hp := polylog 5 ha
  norm_num at hp
  rw [cost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  exact hp

def factor (c a : ℕ) := cost c * ((2:ℝ)^(a+1) + 13)

theorem column_size (p : Exponent) {a n N R c : ℕ} {Q : ℝ} (hn : 2 ≤ n) (hN : n ≤ N)
    (hQ : 1 ≤ Q) (hr : R ≤ scale n (height a Q))
    (B C : Type) [Fintype B] [Fintype C]
    (hb : Fintype.card B ≤ c*(height a Q+1)^3) :
    (Fintype.card (Column (zero_lt_one.trans (scale_gt n (height a Q))) R B C) : ℝ) ≤
      (2:ℝ)^(factor c a * target p n N Q) * Fintype.card C := by
  let m := height a Q
  have hc := column_card (zero_lt_one.trans (scale_gt n m)) (scale_gt n m) R B C
  have hp := target_pos p hn hN hQ
  have hq := rate_one p n (zero_lt_one.trans_le hQ)
  have he : Q ≤ target p n N Q :=
    (le_mul_of_one_le_right (zero_le_one.trans hQ) hq).trans (main_le p hn hN Q)
  have hl : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  have hu : (U₀ n : ℝ) ≤ 13 * target p n N Q :=
    (input_bound hn hN).trans (by linarith)
  refine ((Nat.cast_le (α := ℝ)).mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (bits_le hr hb).trans
  rw [factor,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  exact add_le_add ((height_bounds a hQ).2.1.trans
    (mul_le_mul_of_nonneg_left he (by positivity))) hu

end
end IntervalSums.Upper.Uniform
