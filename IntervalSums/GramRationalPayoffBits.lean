/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalPayoff
public import IntervalSums.EnumeratePriceBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Oracle arguments in the rational score of a label

The argument budget for the ordinary deterministic solver also
suffices for a raw label. No additional precision is needed from
the input score.
-/
namespace IntervalSums.Signed.Gram.Raw
open Upper.NamedKey Upper.NamedKey.GridFit Enumerate Enumerate.PriceData

variable {b c m n H h q v u u' : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

theorem rationalArgument_bits (hh : h ≤ H) {s : ℚ} (hs : Bits b s)
    (sel : Bool → Option Bool) (hq : q ≤ 2^m) (a : Bool)
    (hv : v ≤ 2^m) (hu : u ≤ 2^m) :
    Bits (argumentBits m H b) (rationalArgument h s sel q a v u) := by
  have he : 1 ≤ argumentBits m H b := by unfold argumentBits estimateBits; omega
  unfold rationalArgument
  split
  · exact Bits.one.mono he
  rename_i j hj
  apply (Bits.one.mono he).smaller
  apply (Bits.zero.mono he).larger
  have hp := ((Bits.twoPow h).div hs).div (Bits.nat hq)
  have ha : Bits (m+1+(m+1)) (if a then (u:ℚ) - v else (v:ℚ) - u) := by
    split
    · exact (Bits.nat hu).sub (Bits.nat hv)
    exact (Bits.nat hv).sub (Bits.nat hu)
  have hj' := Bits.nat (show (if j then q else 0) ≤ 2^m by split <;> omega)
  exact (hp.mul (ha.add hj')).mono (c:=argumentBits m H b) (by unfold argumentBits estimateBits; omega)

theorem reported_bits (F : PriceData P L w) (ho : F.Oracle m b c)
    (hs : ∀ z, Bits b (F.scale z)) (sel : Bool → Option Bool)
    (hq : q ≤ 2^m) (z : Z)
    (hv : v ≤ 2^m) (hu : u ≤ 2^m) (hu' : u' ≤ 2^m) :
    Bits c (reported F sel q z v u u') := by
  have hh : F.level z ≤ H := by rw [F.level_eq]; exact L.height_le _
  exact ho z _ _ (rationalArgument_bits hh (hs z) sel hq false hv hu)
    (rationalArgument_bits hh (hs z) sel hq true hv hu')
    (rationalArgument_mem ..) (rationalArgument_mem ..)

end IntervalSums.Signed.Gram.Raw
