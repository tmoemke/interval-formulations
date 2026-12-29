/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSmall
public import IntervalSums.GramRationalGateBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit sizes of intermediate values in the joint reader

An arbitrary proposed list, including an inconsistent one, gives
intervals of bounded size. This controls the powers in the split test
before any proposed answer is known to be correct.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Comparison.Pivot.Band Enumerate

variable {a D d f n b w : ℕ} {S : Finset ℚ}

theorem threshold_le (v : Guess n S) (t : ℚ) : threshold v t ≤ n := by
  unfold threshold
  split
  · exact Nat.le_of_lt_succ (v.val _).isLt
  exact Nat.zero_le _

theorem readCell_bound (v : Guess (perfect a).size S) (c : Cell) :
    (readCell v c).card ≤ 2^a := by
  rw [readCell,Nat.card_Ico]
  exact (Nat.sub_le ..).trans ((threshold_le v _).trans
    ((perfect_size a).trans_le (Nat.sub_le ..)))

theorem leaf_power (v : Guess (perfect a).size S) (c : Cell) (D f : ℕ) :
    Bits (a*(f+1)+1) (((readCell v c).card:ℚ)^degree D (2^f)) :=
  power_bits (readCell_bound v c) D f

theorem word_power (M k : ℕ) :
    ((Upper.D M k)^4)^(Upper.D M k) ≤ 2^(Upper.U M k) := by
  apply (Nat.le_pow_clog (by decide : 1 < 2) _).trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_add_right (localBits (Upper.D M k)) 10).trans (digits M k)

theorem index_bits (u : LeafName n D f) (c : Cell) (hc : Bits b c.lo)
    (hw : Bits w c.width) {y : ℚ} (hy : Bits b y) (d : ℕ) :
    let l := b + (w+2*(f+1))*(f+1)
    let w' := w + 2*(f+1) + (f+2)
    let z := follow c u.path
    Bits (b+l+w') ((y-z.lo)/(z.width/2^(u.bits d))) ∧
      ⌊(y-z.lo)/(z.width/2^(u.bits d))⌋₊ ≤ 2^(b+l+w') := by
  intro l w' z
  obtain ⟨hl,hw'⟩ := follow_bits c hc hw u.path
  have hp := u.depth
  have hk : u.bits d ≤ f+1 := by
    unfold LeafName.bits
    split
    · exact (min_le_left ..).trans (Nat.sub_le ..)
    exact Nat.zero_le _
  have hlo : Bits l z.lo := hl.mono (by unfold l; gcongr)
  have he : Bits w' (z.width/2^(u.bits d)) :=
    (hw'.div (Bits.twoPow _)).mono (by unfold w'; omega)
  have hx := (hy.sub hlo).div he
  exact ⟨hx,hx.floor⟩

theorem raw_bound (M k : ℕ) (u : LeafName n (Upper.D M k) f) (c : Cell) (y : ℚ) :
    (raw (follow c u.path) (u.bits (localBits (Upper.D M k)))
      (localBits (Upper.D M k)) y).val < 2^(Upper.U M k) :=
  Fin.isLt _ |>.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_add_right (localBits (Upper.D M k)) 10).trans (digits M k)))

end IntervalSums.Anchor.Subdivision.Slice.Rational
