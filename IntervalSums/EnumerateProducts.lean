/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Products before fraction reduction

The four numerator and denominator products include both cross
products used in comparisons and the products used in division.
Both possible signed combinations for addition or subtraction are
included before cancelling a common divisor.
-/
namespace IntervalSums.Enumerate

structure Products (b : ℕ) (x y : ℚ) : Prop where
  nn : x.num.natAbs * y.num.natAbs < 2^b
  dd : x.den * y.den < 2^b
  nd : x.num.natAbs * y.den < 2^b
  dn : x.den * y.num.natAbs < 2^b
  plus : (x.num * (y.den:ℤ) + (x.den:ℤ) * y.num).natAbs < 2^b
  minus : (x.num * (y.den:ℤ) - (x.den:ℤ) * y.num).natAbs < 2^b

namespace Bits
variable {b c : ℕ} {x y : ℚ}

theorem products (hx : Bits b x) (hy : Bits c y) : Products (b+c) x y := by
  have hh : ∀ a d : ℕ, 2*a ≤ 2^b → 2*d ≤ 2^c → 2 * (a*d) < 2^(b+c) := by
    intro a d ha hd
    have ht := Nat.mul_le_mul ha hd
    rw [← pow_add] at ht
    have hu := Nat.two_pow_pos (b+c)
    nlinarith
  have h₁ := hh _ _ hx.num hy.num
  have h₂ := hh _ _ hx.den hy.den
  have h₃ := hh _ _ hx.num hy.den
  have h₄ := hh _ _ hx.den hy.num
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · apply (Int.natAbs_add_le _ _).trans_lt
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    omega
  · rw [sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans_lt
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    omega

theorem partialSum {J : Type} {s : Finset J} {f : J → ℚ}
    (hf : ∀ i ∈ s, Bits b (f i)) {t : Finset J} (ht : t ⊆ s) :
    Bits (s.card*b+1) (∑ i ∈ t, f i) :=
  (sum t f (fun i hi => hf i (ht hi))).mono
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Finset.card_le_card ht)))

end Bits
end IntervalSums.Enumerate
