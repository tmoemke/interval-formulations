/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateArithmetic
public import IntervalSums.RationalPrepare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths in the rational change of units

Each additional scale adds at most the cost of one capped ratio.
The estimates also bound the height and the two logarithmic
precision parameters directly in terms of input bit lengths.
-/
namespace IntervalSums.Enumerate.Bits
open Scale.Rational

variable {b c : ℕ} {R x ε : ℚ} {n : ℕ} {ys : List ℚ}

theorem compress_bits (hR : Bits c R) (hx : Bits b x)
    (hy : ∀ y ∈ ys, Bits b y) :
    Bits ((c+b+b)*ys.length+1) (compress R x ys) := by
  induction ys with
  | nil => simpa [compress] using zero
  | cons s ys ih =>
    have hs := hy s (by simp)
    have h := hx.pos
    have hu := (one.mono (by omega : 1 ≤ b+b)).smaller (hx.div hs)
    have hr := ih (fun y he => hy y (List.mem_cons_of_mem _ he))
    cases ys with
    | nil =>
      rw [compress,List.length_singleton,mul_one]
      exact hu.mono (by omega)
    | cons t ys =>
      have ht := hy t (by simp)
      have hd := (hR.mono (by omega : c ≤ c+b+b)).smaller ((ht.div hs).mono (by omega))
      rw [compress,List.length_cons,mul_add,mul_one]
      exact (hu.mono (by omega)).larger ((hd.mul hr).mono (by omega))

def capBits (b : ℕ) := 4 + (b+1) + b
def scaleBits (b i : ℕ) := capBits b + ((capBits b+b+b)*i+1)

theorem cap_bits (hn : n ≤ 2^b) (he : Bits b ε) : Bits (capBits b) (8*n / ε) :=
  ((show Bits 4 8 by constructor <;> decide).mul (nat hn)).div he

theorem ordered_length (ys : List ℚ) : (ordered ys).length ≤ ys.length := by
  rw [ordered,Finset.length_sort]
  exact List.toFinset_card_le ys

theorem prepared_scale (hn : n ≤ 2^b) (he : Bits b ε) (hx : Bits b x)
    (hy : ∀ y ∈ ys, Bits b y) :
    Bits (scaleBits b ys.length) ((prepare n ε ys).scale x) := by
  have hp : ∀ y ∈ ordered ys, Bits b y := by simpa [ordered] using hy
  have hs := compress_bits (cap_bits hn he) hx hp
  exact (cap_bits hn he).mul (hs.mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ordered_length ys)) _))

theorem prepared_height (hn : n ≤ 2^b) (he : Bits b ε) :
    (prepare n ε ys).height ≤ b + ys.length * capBits b :=
  Nat.add_le_add (Nat.clog_le_of_le_pow hn)
    (Nat.mul_le_mul (ordered_length ys) (Nat.clog_le_of_le_pow (cap_bits hn he).ceil))

theorem clog {x : ℚ} (h : Bits b x) : Nat.clog 2 ⌈x⌉₊ ≤ b :=
  Nat.clog_le_of_le_pow h.ceil

theorem precision_bits (he : Bits b ε) :
    Optimization.exponent (ε:ℝ) ≤ 20+b := by
  rw [Optimization.exponent,
    show (2:ℝ)^19 / (ε:ℝ) = ((2^19 / ε : ℚ):ℝ) by push_cast; rfl,ceil_cast]
  exact ((twoPow 19).div he).clog

theorem digits_bits (he : Bits b ε) :
    Scale.digits ((ε:ℝ)/2) ≤ 5+(b+2) := by
  rw [Scale.digits,show 16 / ((ε:ℝ)/2) = ((16 / (ε/2) : ℚ):ℝ) by push_cast; rfl,ceil_cast]
  exact ((show Bits 5 16 by constructor <;> decide).div (he.div
    (show Bits 2 2 by constructor <;> decide))).clog

end IntervalSums.Enumerate.Bits
