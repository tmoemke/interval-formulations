/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumeratePriceBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of penalties and whole tuple prices
-/
namespace IntervalSums.Enumerate.PriceData
open Finset

variable {n H m b c W : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

def directionalBits (m K : ℕ) := K * (K+1+(m+1))+1
def feeBits (m K : ℕ) := 7 + (1+(m+1) + directionalBits m K + directionalBits m K)
def localFeeBits (m W Z : ℕ) := Z*(W+feeBits m (Full.cap m))+1
def priceBits (m W c Z : ℕ) := incomeBits m W c Z + localFeeBits m W Z

theorem directional_bits (m H h K r : ℕ) (dir : Bool) :
    Bits (directionalBits m K) (directional H h K r dir (2^m)) := by
  unfold directional directionalBits
  apply Bits.mono (Bits.sum (b:=K+1+(m+1)) _ _ ?_)
  · rw [card_range]
  intro i hi
  split
  · have := mem_range.mp hi
    exact ((Bits.twoPow ((i+1)/2)).mono (by omega : (i+1)/2+1 ≤ K+1)).div (Bits.twoPow m)
  exact Bits.zero.mono (by omega)

theorem fee_bits (m H h K : ℕ) (u : Fin (2^K)) :
    Bits (feeBits m K) (fee H h K u (2^m)) :=
  (show Bits 7 36 by constructor <;> decide).mul
    (((Bits.one.div (Bits.twoPow m)).add (directional_bits m H h K _ false)).add
      (directional_bits m H h K _ true))

variable [Fintype Z]

theorem localFee_bits (hw : ∀ z, Bits W (D.weight z))
    (m e l r : ℕ) (u : Fin (2^Full.cap m)) :
    Bits (localFeeBits m W (Fintype.card Z)) (D.localFee m e l r u) := by
  unfold localFeeBits localFee
  apply Bits.mono (Bits.sum (b:=W+feeBits m (Full.cap m)) _ _ ?_)
  · rw [card_univ]
  intro z _
  split
  · exact (hw z).absolute.mul (fee_bits ..)
  exact Bits.zero.mono (by unfold feeBits; omega)

theorem price_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hw : ∀ z, Bits W (D.weight z)) (e l u : ℕ) (t : Protocol.Tag n m) :
    Bits (priceBits m W c (Fintype.card Z)) (D.price m e l u t) :=
  (D.income_bits hs hv hw _ _ _ _).sub (D.localFee_bits hw _ _ _ _ _)

end IntervalSums.Enumerate.PriceData
