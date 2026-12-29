/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPaddedRates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Accounting for the compressed endpoint scripts
-/
namespace IntervalSums.Signed.Gram
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n N e u C : ℕ} {Q : ℝ} (a : ℕ)

def keyFrameCost (a e C : ℕ) : ℝ :=
  e * (1000 * (2:ℝ)^(a+1) + 2*C)

theorem FramePlan.general (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hu : (u:ℝ) ≤ C * generalTarget N Q)
    (R : Resources n (height a Q) (moment .infty n Q) N Q u)
    (q : FramePlan n (height a Q) (moment .infty n Q) e) :
    (Nat.card q.Column : ℝ) ≤ (2:ℝ)^(keyFrameCost a e C * generalTarget N Q) := by
  apply ((Nat.cast_le (α := ℝ)).mpr (q.frame_bound R)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [keyFrameCost,mul_assoc _ _ (generalTarget N Q),add_mul,mul_assoc (1000:ℝ),
    mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (general_grid a hN hQ) (by norm_num))
    (mul_le_mul_of_nonneg_left hu (by norm_num))) (Nat.cast_nonneg _)

theorem endpoint_rate (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    target .infty n N Q ≤ 13 * generalTarget N Q := by
  unfold target
  linarith [infty_rate hn hN hQ,(general_parts (hn.trans hN) hQ).2.2]

theorem scripts_real (e : ℕ) {B J : Type} [Fintype B] [Fintype J] (hn : 2 ≤ n) (hN : n ≤ N)
    (hQ : 1 ≤ Q) (hh : Fintype.card J ≤ 16*e*(height a Q+1)^3) :
    (Nat.card (Column (zero_lt_one.trans (scale_gt n (height a Q))) (scale n (height a Q))
      J B) : ℝ) ≤
      (2:ℝ)^((factor (16*e) a * 13) * generalTarget N Q) * Nat.card B := by
  classical
  have hs := column_size .infty (a := a) (R := scale n (height a Q)) (c := 16*e)
    hn hN hQ le_rfl J B hh
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc (factor (16*e) a) 13]
  exact mul_le_mul_of_nonneg_left (endpoint_rate hn hN hQ) (by unfold factor Upper.Uniform.cost; positivity)

theorem separate_general (hN : 2 ≤ N) (hQ : 1 ≤ Q) (c : ℝ) :
    (2:ℝ)^(c * generalTarget N Q) ≤
      (2:ℝ)^(⌈c⌉₊ * (Q * logTwo (2*Q))) * (N:ℝ)^⌈c⌉₊ := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (zero_le_one.trans (general_parts hN hQ).1))).trans
  rw [generalTarget,mul_add,Real.rpow_add (by norm_num : (0:ℝ) < 2),
    mul_comm (⌈c⌉₊:ℝ) (logTwo N),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    exp_log hp]

end
end IntervalSums.Signed.Gram
