/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateScaleBits
public import IntervalSums.RationalNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of grid coordinates and names

No positivity assumption on the total weight is needed, including
when a whole height class vanishes. The coordinates are evaluated
only at physical positions through the exclusive upper cut.
-/
namespace IntervalSums.Enumerate
open Finset Packets Protocol

variable {b n m k H : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

def coordBits (b z : ℕ) :=
  b+2 + (b+1 + (z*b+1) + (3*(z*b+1)+1))

theorem coord_bits (hn : n ≤ 2^b) {v : Z → ℚ} (hv : ∀ z, Bits b (v z))
    (cuts : Fin 3 → Z → ℕ) {t : ℕ} (ht : t ≤ n+1) :
    Bits (coordBits b (Fintype.card Z)) (coord n v cuts t) := by
  have hp : t ≤ 2^(b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₁ : Bits (Fintype.card Z * b + 1) (∑ z, |v z|) := by
    simpa only [card_univ] using Bits.sum univ (fun z => |v z|) (fun z _ => (hv z).absolute)
  have h₂ (i : Fin 3) : Bits (Fintype.card Z * b + 1)
      (∑ z, if cuts i z < t then |v z| else 0) := by
    apply Bits.mono (Bits.sum (b:=b) _ _ ?_)
    · rw [card_univ]
    intro z _
    split
    · exact (hv z).absolute
    exact Bits.zero.mono (hv z).pos
  have h₃ := Bits.sum univ _ (fun i _ => h₂ i)
  rw [card_univ,Fintype.card_fin] at h₃
  exact (Bits.nat hp).add (((Bits.nat hn).div h₁).mul h₃)

omit [Fintype Z] in
theorem weighted_bits {v : Z → ℚ} (hv : ∀ z, Bits b (v z)) (e : Z → ℕ) (h : ℕ) (z : Z) :
    Bits b (heightWeight e v h z) := by
  unfold heightWeight
  split
  · exact hv z
  exact Bits.zero.mono (hv z).pos

theorem digits_le (hn : n ≤ 2^b) : digits n ≤ b+4 := by
  apply Nat.succ_le_succ
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := Nat.two_pow_pos b
  omega

theorem dyadic_le {x y : ℚ} {u : ℕ} (hx : Bits u x) (hy : Bits u y) :
    dyadic (x-y) ≤ u+u :=
  (hx.sub hy).clog

def resolutionBits (m : ℕ) := m + 2*Full.cap m

theorem precision_le (hk : k < Full.cap m) : precision m k ≤ 2^resolutionBits m := by
  rw [resolutionBits,pow_add,mul_comm 2,pow_mul]
  have hv : k+1 ≤ 2^Full.cap m := hk.trans_le Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)

theorem read_le (hk : k < Full.cap m) (e a : ℕ) (u : Contents m)
    (d : ℕ) (p : Fin 96) (i : Fin 3) (v : ℕ) :
    read e a u k d p i v ≤ 2^(resolutionBits m+1) := by
  have hh : ListCode.cells m k ≤ 2^(resolutionBits m+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (precision_le hk)
  rw [Packets.read,dif_pos hk]
  by_cases hd : d ≤ k+(m-k/2)
  · rw [dif_pos hd]
    unfold unpack
    split
    · dsimp only
      split
      · exact Nat.le_trans (Fin.isLt _).le hh
      exact Nat.zero_le _
    exact Nat.zero_le _
  rw [dif_neg hd]
  exact Nat.zero_le _

end IntervalSums.Enumerate
