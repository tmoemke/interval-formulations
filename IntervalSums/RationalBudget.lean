/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalTime
public import IntervalSums.EnumerateBitBounds
public import IntervalSums.EnumerateIndexBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common bit budget

The first five terms cover the input, rescaled entries, oracle
arguments, internal grid tests and rank indices. The scan budget
includes discarded offers. List indices are accounted for separately.
-/
namespace IntervalSums.Enumerate.Data
set_option exponentiation.threshold 16384

variable {N n b i z k m H r : ℕ}

def operand (N n b i z k m H : ℕ) :=
  N + sizeBits b i + scoreBits b i + gridBits b z m + indexBits H m +
    storageBits n b k i z + k + 32

theorem operand_le (hN : 1024 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hi : i ≤ N)
    (hz : z ≤ N) (hk : Within N k r) (hH : H ≤ heightBits b i) (hm : m ≤ 20+b) :
    Within N (operand N n b i z k m H) (2*r + 2048) := by
  have ht : 2 ≤ N := by omega
  have h₀ := Within.one (le_refl N)
  have h₁ := size_within hN hb hi
  have h₂ := score_within hN hb hi
  have h₃ := grid_within hN hb hz hm
  have hh : Within N H 50 := le_trans hH (height_within hN hb hi)
  have h₄ := index_within hN hb hh hm
  have h₅ := storage_within hN hn hb hi hz hk
  have h₆ := Within.one (by omega : 32 ≤ N)
  exact Within.raise ht
    (Within.add ht (Within.add ht (Within.add ht (Within.add ht
      (Within.add ht (Within.add ht (Within.add ht h₀ h₁) h₂) h₃) h₄) h₅) hk) h₆) (by omega)

theorem operand_bounds :
    N ≤ operand N n b i z k m H ∧ sizeBits b i ≤ operand N n b i z k m H ∧
    scoreBits b i ≤ operand N n b i z k m H ∧ gridBits b z m ≤ operand N n b i z k m H ∧
    indexBits H m ≤ operand N n b i z k m H ∧
    storageBits n b k i z ≤ operand N n b i z k m H ∧ k ≤ operand N n b i z k m H := by
  unfold operand
  omega

/-- Any position, including the end sentinel, fits in this many bits. -/
def pointer (steps : ℕ) := Nat.clog 2 (steps+1)

theorem pointer_spec {steps j : ℕ} (hj : j ≤ steps) : j < 2 ^ pointer steps :=
  (Nat.lt_succ_of_le hj).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem pointer_le {R steps : ℕ} (hr : 2 ≤ R) (hs : Within R steps 8250) :
    Within R (pointer steps) 8252 := by
  have hp : pointer steps ≤ steps+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact hp.trans (Within.add hr hs (Within.one (by omega : 1 ≤ R)))

theorem within_lift {R x t : ℕ} (hN : N ≤ R) (hx : Within N x t) : Within R x t :=
  le_trans hx (Nat.pow_le_pow_left hN t)

/-- Allow polynomial cost in the operand and address lengths per
primitive, including table access and exact score evaluation. -/
def charge (steps B degree : ℕ) := steps * (B + pointer steps)^degree

def exponentBound (r degree : ℕ) := 8250 + (2*r + 2048 + 8252 + 1)*degree

theorem charge_le {R steps B : ℕ} (hr : 2 ≤ R)
    (hs : Within R steps 8250) (hB : Within R B (2*r+2048)) (degree : ℕ) :
    Within R (charge steps B degree) (exponentBound r degree) :=
  hs.mul ((Within.add hr hB (pointer_le hr hs)).pow degree)

end IntervalSums.Enumerate.Data

