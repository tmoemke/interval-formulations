/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Seed, header, raw-position and extra-request costs

The overhead bounds use the small-parameter hypothesis only through
P² ≤ 9q₀. The extra-request estimate permits any fixed power of the
logarithm, including all polynomially many levels, grids and paths.
-/

namespace IntervalSums.Upper
open Finset Lower Mixed
noncomputable section

variable {P m k : ℕ}

def seeds (P m : ℕ) : ℝ :=
  ∑ k ∈ range (Full.cap m), (Nat.clog 2 (U P k) : ℝ)^2

def headers (P m : ℕ) : ℝ :=
  (P + Full.cap m + 10 : ℝ) * ((m:ℝ)+1)^2

def raw (P m : ℕ) : ℝ :=
  (P + Full.cap m + 10 : ℝ) * logTwo (P + Full.cap m + 10 : ℝ)

def extras (m b : ℕ) : ℝ := ((2:ℝ)^m)^(2/3:ℝ) * ((m:ℝ)+1)^b

def overhead (P m b : ℕ) := seeds P m + headers P m + raw P m + extras m b

theorem cap_cast (m : ℕ) : (Full.cap m : ℝ) = 2 * (m + 1 : ℝ) := by
  simp [Full.cap]

theorem logs (hP : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    logTwo (P + Full.cap m + 10 : ℝ) ≤ m + 4 := by
  have hp : (P:ℝ) ≤ 3 * 2^m := by
    have hu := one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^m)]
  have hm : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  have hs : P + Full.cap m + 10 ≤ (2:ℝ)^(m+4) := by
    rw [cap_cast,pow_add]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply (log_mono (by positivity) hs).trans
  rw [log_dyadic]
  push_cast
  exact le_rfl

theorem seed_cost (hP : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    seeds P m ≤ 80000000 * 2^m := by
  have h (k : ℕ) (hk : k ∈ range (Full.cap m)) :
      (Nat.clog 2 (U P k) : ℝ)^2 ≤ (78*((m:ℝ)+1))^2 := by
    have hl := mem_range.mp hk
    have hn : 0 < D P k := by unfold D; omega
    have he : (D P k : ℝ) ≤ P + Full.cap m + 10 := by
      exact_mod_cast (show D P k ≤ P + Full.cap m + 10 by unfold D; omega)
    have hd := (log_mono (by positivity) he).trans (logs hP)
    have ht : (Nat.clog 2 (U P k) : ℝ) ≤ 13 * ((width P k : ℝ)+1) := by
      exact_mod_cast width_le P k
    unfold width at ht
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith [clog_le hn,Nat.cast_nonneg (α := ℝ) m]
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul,cap_cast]
  have hs := pow_le_pow_right₀ (show (1:ℝ) ≤ m+1 by simp) (by decide : 3 ≤ 4)
  linarith [fourth m,show (0:ℝ) ≤ 2^m by positivity]

theorem header_cost (hP : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    headers P m ≤ 90000 * 2^m := by
  unfold headers
  rw [cap_cast]
  have hs (b : ℕ) (hb : b ≤ 4) := pow_le_pow_right₀
    (show (1:ℝ) ≤ m+1 by simp) hb
  linarith [fourth m,hs 3 (by decide),hs 2 (by decide),sq_nonneg ((P:ℝ)-((m:ℝ)+1)^2),
    show (0:ℝ) ≤ 2^m by positivity]

theorem raw_cost (hP : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    raw P m ≤ 4 * headers P m := by
  have he : logTwo (P + Full.cap m + 10 : ℝ) ≤ 4 * ((m:ℝ)+1)^2 := by
    nlinarith [logs hP,Nat.cast_nonneg (α := ℝ) m]
  unfold raw headers
  rw [mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem extras_cost (m b : ℕ) :
    extras m b ≤ (1 + 6*(b:ℝ))^b * 2^m := by
  let q := (2:ℝ)^m
  have hp : 1 ≤ q := one_le_pow₀ (by norm_num)
  have he := polylog (b*3) hp
  unfold q at he
  rw [log_dyadic,add_comm 1 (m:ℝ)] at he
  push_cast at he
  rw [show (2:ℝ) * (b*3 : ℝ) = 6*b by ring,pow_mul,pow_mul] at he
  unfold extras
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have hh : (q^(2/3:ℝ))^3 = q^2 := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hp)]
    norm_num
  rw [mul_pow,mul_pow,hh]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg q)).trans
  exact le_of_eq (by unfold q; ring)

theorem overhead_bound (b : ℕ) (hP : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    overhead P m b ≤ (81000000 + (1+6*(b:ℝ))^b) * 2^m := by
  unfold overhead
  linarith [seed_cost hP,header_cost hP,raw_cost hP,extras_cost m b,
    show (0:ℝ) ≤ 2^m by positivity]

end
end IntervalSums.Upper
