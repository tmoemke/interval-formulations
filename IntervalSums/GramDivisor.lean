/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramBounds
public import IntervalSums.GramRationalPayoffBits
public import IntervalSums.GramOutputSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One common denominator for all output weights

Only the final weights of the score readers need general rational
numbers. Taking a product over addresses and tags keeps the bit length
polynomial in the enumeration budget.
-/
namespace IntervalSums.Signed.Gram
open Finset Flow.TreeGram

variable {J : Type} [Fintype J] (f : J → ℚ) (K : ℕ)

def divisor := 2^K * ∏ j, (f j).den

theorem divisor_pos : 0 < divisor f K :=
  Nat.mul_pos (Nat.two_pow_pos _) (prod_pos (fun i _ => (f i).den_pos))

theorem divisor_dvd : 2^K ∣ divisor f K := dvd_mul_right _ _

theorem divisor_le {c : ℕ} (h : ∀ i, Enumerate.Bits c (f i)) :
    divisor f K ≤ 2^(K + c * Fintype.card J) := by
  rw [divisor,pow_add,pow_mul]
  apply Nat.mul_le_mul_left
  simpa using (prod_le_prod' (s:=univ) (f:=fun i => (f i).den) (g:=fun _ => 2^c)
    (fun i _ => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (h i).den))

omit [Fintype J] in
theorem price_bound {c d : ℕ} (i : J) (h : Enumerate.Bits c (f i))
    (hd : 0 < d) (hi : (f i).den ∣ d) :
    Bound d 1 (2^c * d) (f i) := by
  obtain ⟨q,hq⟩ := hi
  refine ⟨(f i).num * (q:ℤ),?_,?_⟩
  · have hq' : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hd)
    rw [pow_one,hq,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_div_mul_right _ _
      (show (q:ℚ) ≠ 0 by positivity),Rat.num_div_den]
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.num)
    (by rw [hq]; exact Nat.le_mul_of_pos_left _ (f i).den_pos)

theorem divisor_weight {c : ℕ} (h : ∀ i, Enumerate.Bits c (f i)) (i : J) :
    Bound (divisor f K) 1 (2^c * divisor f K) (f i) :=
  price_bound f i (h i) (divisor_pos f K)
    (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _)

end IntervalSums.Signed.Gram

