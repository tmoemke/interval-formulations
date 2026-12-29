/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ShortHeaderSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Quadratically many independent header families

There are enough groups for a separate short header at each site.
The two length exponents use a common allowance for the entire family.
Squaring the logarithm of the number of digits keeps the input cost
linear in the logarithm of the physical length.
-/
namespace IntervalSums.Upper.ShortHeader
open Finset Lower
noncomputable section

private theorem precision {P m : ℕ} (hp : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    (P:ℝ) ≤ 3 * ((2:ℝ)^m)^(2/3:ℝ) := by
  have hq : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hq)]
  have he := Real.rpow_le_rpow_of_exponent_le hq
    (by norm_num : (1:ℝ) ≤ 2/3 * ((2:ℕ):ℝ))
  rw [Real.rpow_one] at he
  exact hp.trans (mul_le_mul (by norm_num) he (by positivity) (by positivity))

private theorem extra_allowance (P m : ℕ) : extras m 6 ≤ overhead P m 6 := by
  have hs : 0 ≤ seeds P m := sum_nonneg fun _ _ => sq_nonneg _
  have hh : 0 ≤ headers P m := by unfold headers; positivity
  have hr : 0 ≤ raw P m := by
    apply mul_nonneg (by positivity)
    apply log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) (Full.cap m)]
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg hs hh) hr)

private theorem bits {L p a x y : ℝ} (ha : 1 ≤ a)
    (hL : L^2 ≤ 104*x) (h₆ : a^6 ≤ y) (hp : p*a^4 ≤ 3*y) :
    (2*L + 8*((p + 2*a + 10)*a)) * (2*a) * a^2 ≤ 10000 * (x+y) := by
  have h₄ := pow_le_pow_right₀ ha (by decide : 4 ≤ 6)
  have h₅ := pow_le_pow_right₀ ha (by decide : 5 ≤ 6)
  linarith [sq_nonneg (L-a^3),sq_nonneg L,sq_nonneg (a^3)]

theorem expanded (c : ℕ) {n N m P : ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (hp : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    (Nat.card (Family n m P (c*(m+1)^2)) : ℝ) ≤
      (2:ℝ)^(((10000*c:ℕ):ℝ) * (logTwo N + overhead P m 6)) := by
  have hcard : Fintype.card (Family n m P (c*(m+1)^2)) ≤
      2^((2 * Nat.clog 2 (Packets.digits n) + 8 * budget m P) * Full.cap m * (c*(m+1)^2)) := by
    unfold Family
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (code_count n m P) _) _).trans
    rw [← pow_mul,← pow_mul,← mul_assoc]
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le (α := ℝ) |>.mpr hcard).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold budget
  push_cast
  rw [cap_cast,← mul_assoc,mul_right_comm,mul_right_comm (10000:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have ha : 1 ≤ (m:ℝ)+1 := by simp
  have hq : 1 ≤ ((2:ℝ)^m)^(2/3:ℝ) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  apply bits ha
  · have hd := (Nat.cast_le (α := ℝ) |>.mpr (digits_bound n)).trans (input_bound hn hN)
    have hl := Nat.cast_le (α := ℝ) |>.mpr
      (square_clog (show 0 < Packets.digits n from Nat.succ_pos _))
    push_cast at hl
    linarith
  · exact (le_mul_of_one_le_left (by positivity) hq).trans (extra_allowance P m)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (extra_allowance P m) (by norm_num : (0:ℝ) ≤ 3))
    unfold extras
    rw [← mul_assoc]
    exact mul_le_mul (precision hp) (pow_le_pow_right₀ ha (by decide)) (by positivity) (by positivity)

end
end IntervalSums.Upper.ShortHeader
