/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalSize
public import IntervalSums.UpperParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Absorbing the integer construction budget in the time estimate

The ceiling supplies the column count, and the squared enumeration
budget pays for the product of the word length and number of scales.
The final estimate also allows a separate input bit length.
-/

namespace IntervalSums.Signed.Gram.Time
noncomputable section

open Upper Mixed

variable {n N L C t x : ℕ} {ε : ℝ}

def B (n N : ℕ) (ε : ℝ) (p : Exponent) (C : ℕ) : ℕ :=
  ⌈(2:ℝ)^((C:ℝ) * (1/ε * rate p n (1/ε))) * (N:ℝ)^C⌉₊ +
    (Enumerate.budget (4*N) ε)^2 + 1024

def D (C : ℕ) := C + (165388 * 2^20 * 2 + 10) + 3

def D' (C t : ℕ) := D C * t

theorem columns (n N : ℕ) (ε : ℝ) (p : Exponent) (C : ℕ) :
    (2:ℝ)^((C:ℝ) * (1/ε * rate p n (1/ε))) * (N:ℝ)^C ≤ B n N ε p C := by
  apply (Nat.le_ceil _).trans
  exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem enumeration (n N : ℕ) (ε : ℝ) (p : Exponent) (C : ℕ) :
    (Enumerate.budget (4*N) ε)^2 ≤ B n N ε p C :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

private def G (a : ℝ) (N d : ℕ) := (2:ℝ)^((d:ℝ)*a) * (N:ℝ)^d

private theorem mono {a : ℝ} {i j : ℕ} (ha : 0 ≤ a) (hn : 1 ≤ N)
    (h : N ≤ L) (hd : i ≤ j) :
    G a N i ≤ G a L j := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl : (N:ℝ) ≤ L := by exact_mod_cast h
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) ha))
    ((pow_le_pow_right₀ hn' hd).trans (pow_le_pow_left₀ (by positivity) hl j))
    (by positivity) (by positivity)

private theorem ordinary {a : ℝ} {i : ℕ} (ha : 0 ≤ a) :
    (N:ℝ)^i ≤ G a N i :=
  le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))

private theorem base {a : ℝ} (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : 1/ε ≤ a) (hd : 165388 * 2^20 * 2 + 10 ≤ C) :
    (((Enumerate.budget (4*N) ε)^2 : ℕ):ℝ) ≤ G a N C := by
  have hh : Enumerate.Within (Enumerate.budget (4*N) ε)
      ((Enumerate.budget (4*N) ε)^2) 2 := le_rfl
  refine (hh.real he he').trans ?_
  have h₀ : 0 ≤ a := (show 0 ≤ 1/ε by positivity).trans ha
  have hd' : ((165388:ℝ)*2^20*(2:ℝ)) ≤ C := by
    exact_mod_cast (by omega : 165388*2^20*2 ≤ C)
  have he'' : ((165388:ℝ)*2^20*(2:ℝ))/ε ≤ C * a := by
    rw [← mul_one_div]
    exact mul_le_mul hd' ha (by positivity) (by positivity)
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hx : (((4*N:ℕ):ℝ))^2 ≤ (N:ℝ)^C := by
    push_cast
    calc
      _ ≤ ((N:ℝ)^2 * N)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) _
      _ = (N:ℝ)^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) he'') hx
    (by positivity) (by positivity)

theorem sum_le (p : Exponent) (C : ℕ)
    (hn : 2 ≤ n) (hN : n ≤ N) (he : 0 < ε) (he' : ε ≤ 1) (hL : N ≤ L) :
    ((B n N ε p C + L : ℕ):ℝ) ≤
      (2:ℝ)^((D C:ℝ) * (1/ε * rate p n (1/ε))) * (L:ℝ)^(D C) := by
  let a := 1/ε * rate p n (1/ε)
  let d := C + (165388 * 2^20 * 2 + 10)
  have ha : 1/ε ≤ a := le_mul_of_one_le_right (by positivity) (rate_one p n (by positivity))
  have h₀ : 0 ≤ a := (by positivity : 0 ≤ 1/ε).trans ha
  have hd : 10 ≤ d := by unfold d; omega
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have h₁ : (1:ℝ) ≤ L := by linarith
  have hv : (⌈G a N C⌉₊:ℝ) ≤ G a L d + 1 := by
    refine (Nat.ceil_lt_add_one (by unfold G; positivity)).le.trans ?_
    exact add_le_add_left (mono h₀ (by omega) hL (Nat.le_add_right _ _)) _
  have hb : (((Enumerate.budget (4*N) ε)^2 : ℕ):ℝ) ≤ G a L d :=
    (base (by omega) he he' ha (Nat.le_add_left _ C)).trans (mono h₀ (by omega) hL le_rfl)
  have hx : (L:ℝ) ≤ G a L d :=
    (le_self_pow₀ h₁ (by omega : d ≠ 0)).trans (ordinary h₀)
  have hy : (1024:ℝ) ≤ G a L d := by
    refine le_trans (b := (L:ℝ)^10) ?_ ((pow_le_pow_right₀ h₁ hd).trans (ordinary h₀))
    exact le_trans (by norm_num : (1024:ℝ) ≤ 2^10)
      (pow_le_pow_left₀ (by norm_num) h₂ _)
  have hz : (8:ℝ) ≤ (L:ℝ)^3 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) h₂ _)
  refine le_trans (b := G a L d * 8) ?_ ?_
  · change ((⌈G a N C⌉₊ + (Enumerate.budget (4*N) ε)^2 + 1024 + L : ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hv,hb,hx,hy]
  refine (mul_le_mul_of_nonneg_left hz (by unfold G; positivity)).trans ?_
  change G a L d * (L:ℝ)^3 ≤ G a L (d+3)
  unfold G
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right d 3)) h₀)) (by positivity)

theorem B_le (p : Exponent) (C : ℕ)
    (hn : 2 ≤ n) (hN : n ≤ N) (he : 0 < ε) (he' : ε ≤ 1) :
    (B n N ε p C:ℝ) ≤
      (2:ℝ)^((D C:ℝ) * (1/ε * rate p n (1/ε))) * (N:ℝ)^(D C) :=
  (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (sum_le p C hn hN he he' le_rfl)

theorem cost_le (p : Exponent) (C t : ℕ)
    (hn : 2 ≤ n) (hN : n ≤ N) (he : 0 < ε) (he' : ε ≤ 1) (hL : N ≤ L)
    (hx : x ≤ (B n N ε p C + L)^t) :
    (x:ℝ) ≤ (2:ℝ)^((D' C t:ℝ) * (1/ε * rate p n (1/ε))) * (L:ℝ)^(D' C t) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr hx).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (sum_le p C hn hN he he' hL) t).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← pow_mul,
    D',Nat.cast_mul,mul_right_comm]

end
end IntervalSums.Signed.Gram.Time
