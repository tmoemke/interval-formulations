/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateBits
public import Mathlib.Data.Rat.Floor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational bit budgets for the local arithmetic
-/
namespace IntervalSums.Enumerate.Bits

variable {b c : ℕ} {x y : ℚ}

theorem pos (hx : Bits b x) : 1 ≤ b := by
  by_contra! h
  have hd := hx.den
  rw [show b = 0 by omega,pow_zero] at hd
  have := x.den_pos
  omega

theorem zero : Bits 1 0 := by constructor <;> decide
theorem one : Bits 1 1 := by constructor <;> decide

theorem nat {n : ℕ} (hn : n ≤ 2^b) : Bits (b+1) n := by
  constructor
  · rw [Rat.num_natCast,Int.natAbs_natCast,pow_succ']
    exact Nat.mul_le_mul_left _ hn
  rw [Rat.den_natCast,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.two_pow_pos _)

theorem twoPow (b : ℕ) : Bits (b+1) ((2:ℚ)^b) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using nat (le_refl (2^b))

theorem neg (hx : Bits b x) : Bits b (-x) := by
  constructor
  · simpa using hx.num
  simpa using hx.den

theorem absolute (hx : Bits b x) : Bits b |x| := by
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact hx.neg

theorem sub (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem inv (hx : Bits b x) : Bits b x⁻¹ := by
  by_cases h : x = 0
  · simpa [h] using zero.mono hx.pos
  have hs : x.num.sign.natAbs ≤ 1 := by
    rcases x.num with (_|_)|_ <;> simp [Int.sign]
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    apply le_trans _ hx.den
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hs).trans_eq (one_mul _))
  rw [Rat.den_inv_of_ne_zero h]
  exact hx.num

theorem div (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem smaller (hx : Bits b x) (hy : Bits b y) : Bits b (min x y) :=
  (min_choice x y).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

theorem larger (hx : Bits b x) (hy : Bits b y) : Bits b (max x y) :=
  (max_choice x y).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

theorem sum {J : Type} (s : Finset J) (f : J → ℚ) (hf : ∀ i ∈ s, Bits b (f i)) :
    Bits (s.card*b+1) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,
      show (s.card+1)*b+1 = b+(s.card*b+1) by ring]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem ceil (hx : Bits b x) : ⌈x⌉₊ ≤ 2^b := by
  apply Nat.ceil_le.mpr
  have hd : 1 ≤ (x.den:ℚ) := by exact_mod_cast x.den_pos
  have hn : (x.num : ℚ) ≤ ↑(2^b : ℕ) := by
    exact_mod_cast (show x.num ≤ ↑(2^b : ℕ) by have := hx.lt.1; omega)
  conv_lhs => rw [← Rat.num_div_den x]
  exact (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
    (hn.trans (le_mul_of_one_le_right (by positivity) hd))

theorem floor (hx : Bits b x) : ⌊x⌋₊ ≤ 2^b :=
  (Nat.floor_le_ceil x).trans hx.ceil

end IntervalSums.Enumerate.Bits
