/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateCompact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounding arithmetic and bit costs by a common power

Use the same exponential factor as the enumeration, with the input
length included in the polynomial factor. Powers may depend on the
fixed polynomial bound for evaluation of an input score.
-/
namespace IntervalSums.Enumerate
open Optimization

def Within (R x k : ℕ) := x ≤ R^k

namespace Within
variable {R a b i j : ℕ}

theorem one (h : a ≤ R) : Within R a 1 := by rwa [Within,pow_one]

theorem add (hR : 2 ≤ R) (ha : Within R a i) (hb : Within R b j) :
    Within R (a+b) (i+j+1) := by
  have h : 0 < R := by omega
  have ha' := le_trans ha (Nat.pow_le_pow_right h (Nat.le_add_right i j))
  have hb' := le_trans hb (Nat.pow_le_pow_right h (Nat.le_add_left j i))
  refine (Nat.add_le_add ha' hb').trans ?_
  rw [← Nat.mul_two,pow_succ]
  exact Nat.mul_le_mul_left _ hR

theorem mul (ha : Within R a i) (hb : Within R b j) : Within R (a*b) (i+j) := by
  rw [Within,pow_add]
  exact Nat.mul_le_mul ha hb

theorem pow (ha : Within R a i) (j : ℕ) : Within R (a^j) (i*j) := by
  rw [Within,pow_mul]
  exact Nat.pow_le_pow_left ha j

theorem raise (hR : 2 ≤ R) (ha : Within R a i) (hi : i ≤ j) :
    Within R a j := le_trans ha (Nat.pow_le_pow_right (by omega) hi)

theorem real {N k x : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hx : Within (budget N ε) x k) :
    (x:ℝ) ≤ (2:ℝ)^((165388*2^20*(k:ℝ))/ε) * (N:ℝ)^k := by
  unfold Within budget at hx
  refine (Nat.cast_le (α := ℝ) |>.mpr hx).trans ?_
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_comm,← pow_mul,
    ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ he]
  have hr := (lt_div_iff₀ he).mp (resolution_size he he')
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) k)]

end Within

/-- Infer a degree by successive sums, products and powers. -/
macro "bound_poly" : tactic =>
  `(tactic|
    (apply Within.raise (by omega)
     · repeat' first
       | assumption
       | apply Within.add (by omega)
       | apply Within.mul
       | apply Within.pow
       | solve | apply Within.one; omega
     · first | decide | omega))

end IntervalSums.Enumerate

