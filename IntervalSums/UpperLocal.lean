/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperGrid
public import IntervalSums.ComparisonCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Encoding actual comparison requests

The comparison seed range, probe budget and pruned-description budget
use the same distance-dependent parameter D. No choice of an objective
enters these counts.
-/

namespace IntervalSums.Upper
open Finset Lower Mixed
noncomputable section

def U (P k : ℕ) := (D P k + 10)^6

def width (P k : ℕ) := Nat.clog 2 (D P k)

def localDigits (P k : ℕ) := ⌈(D P k : ℝ) * logTwo ((D P k : ℝ)^4)⌉₊

theorem digits_le (P k : ℕ) : localDigits P k + 10 ≤ U P k := by
  let d := D P k
  have hd : 6 ≤ d := by unfold d D; omega
  have hp : (0:ℝ) < d := by positivity
  have he : localDigits P k ≤ 8*d^2 := by
    apply Nat.ceil_le.mpr
    rw [log_pow]
    change (d:ℝ) * ((4:ℕ) * logTwo d) ≤ _
    push_cast
    linarith [mul_le_mul_of_nonneg_left (log_bound hp) hp.le]
  have hw : (d+10)^3 ≤ (d+10)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ hw
  nlinarith [Nat.zero_le (d^3)]

theorem width_le (P k : ℕ) : Nat.clog 2 (U P k) ≤ 13 * (width P k + 1) := by
  have hd : 6 ≤ D P k := by unfold D; omega
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (D P k)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have he : D P k + 10 ≤ 2^(2 + width P k) := by
    rw [pow_add]
    unfold width
    omega
  apply (Nat.pow_le_pow_left he 6).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem code_bits (P k : ℕ) :
    36 * Comparison.steps (U P k) + 11 ≤ 60000 * (width P k + 1) := by
  unfold Comparison.steps
  have := width_le P k
  omega

theorem walk_codes (P k r : ℕ) :
    Fintype.card (Fin r → Comparison.Code (Comparison.steps (U P k))) ≤
      2^(r * (60000 * (width P k + 1))) := by
  apply (Comparison.multiple_codes _ _).trans
  rw [Nat.mul_comm r]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (code_bits _ _))

/-- The actual code length before rounding the cubic inequality. -/
def request (P k m v b r : ℕ) :=
  Anchor.Description.bits m v b (width P k) + r * (36 * Comparison.steps (U P k) + 11)

theorem cubic {m s v b : ℕ} (P k : ℕ) (hb : s*2^b ≤ 2*2^m) (hv : v ≤ s*(b+2))
    (r : ℕ) (hr : r ≤ s*(b+2)^2) :
    (request P k m v b r : ℝ)^3 ≤
      (64 * (38+60000) * (width P k + 1 : ℝ))^3 * s * ((2:ℝ)^m)^2 := by
  have he := Anchor.Search.budget (width P k) 60000 hb hv r hr
  have hs : request P k m v b r ≤ Anchor.Description.bits m v b (width P k) +
      r * (60000 * (width P k + 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left r (code_bits P k)) _
  exact_mod_cast (Nat.pow_le_pow_left hs 3).trans he

theorem width_rate (p : Exponent) (n k : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    (width (moment p n Q) k : ℝ) + 1 ≤ 5 * rate p n Q * (1+k) := by
  let b := beta p n Q
  have hb : 0 ≤ b := beta_nonneg p n hQ
  have hp : (moment p n Q : ℝ) ≤ 2+b := (moment_bounds p n hQ).2.2
  have hk : (k:ℝ) + 1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have hs : (D (moment p n Q) k : ℝ) ≤ (2+b)*2^(k+2) := by
    rw [D,pow_add]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 2 + b),
      mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k)]
  have hd : 0 < D (moment p n Q) k := by unfold D; omega
  have hl := log_mono (by positivity) hs
  rw [log_mul (by positivity) (by positivity),log_dyadic] at hl
  change _ ≤ rate p n Q + _ at hl
  push_cast at hl
  have hu := rate_one p n hQ
  unfold width
  linarith [clog_le hd,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) k)]

end
end IntervalSums.Upper
