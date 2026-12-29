/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOutputBudget
public import IntervalSums.GramCompressedSize
public import IntervalSums.GramOverlapSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State budgets for all address and incidence tests

The alphabet of recent turns and the set of subsets of a batch are
counted separately. No bound on a numerical scale is required.
-/
namespace IntervalSums.Signed.Gram
open Upper Enumerate Literal

structure Allowance (B n H m : ℕ) : Prop where
  room : 60 ≤ B
  length : n ≤ B
  height : H ≤ B
  marks : 2^m ≤ B
  subsets : 2^(2^m) ≤ B
  turns : 2^Full.cap m ≤ B

namespace Allowance
variable {B n H m : ℕ} (a : Allowance B n H m)
include a

theorem two : 2 ≤ B := le_trans (by decide) a.room
theorem enough : 27 ≤ B := le_trans (by decide) a.room
theorem cap : Full.cap m ≤ B := (Nat.lt_two_pow_self.le.trans a.turns)

theorem tag : Within B (Fintype.card (TurnRead.Physical.Direct.Tag n m)) 23 := by
  rw [tag_count]
  have h := Within.add a.two (Within.one a.length) (Within.one (show 1 ≤ B by
    exact le_trans (by decide) a.room))
  exact (((Within.one (le_trans (by decide : 9 ≤ 60) a.room)).mul
    (Within.one a.turns)).mul ((Within.one a.marks).pow 3)).mul (h.pow 6)

theorem sites : Within B ((H+1)*3*Full.cap m*(n+1)^4) 17 := by
  have h := Within.one (le_trans (by decide : 1 ≤ 60) a.room)
  have f := Within.add a.two (Within.one a.length) h
  have g := Within.add a.two (Within.one a.height) h
  exact ((g.mul (Within.one (le_trans (by decide : 3 ≤ 60) a.room))).mul
    (Within.one a.cap)).mul (f.pow 4)

theorem options : Within B (optionsLimit n H m) 20 :=
  Within.add a.two (Within.one (le_trans (by decide : 1 ≤ 60) a.room))
    (a.sites.mul (Within.one (le_trans (by decide : 8 ≤ 60) a.room)))

theorem pair : Within B (pairLimit n H m) 153 :=
  (reader_fits a.enough a.length a.marks a.subsets).mul
    ((a.options.pow 4).mul ((Within.one a.two).pow 9))

theorem compressed : Within B (compressedLimit n H m) 225 :=
  a.pair.mul ((row_fits a.enough a.subsets).pow 4)

theorem site : Within B (2^(6*2^m + 15)) 21 := by
  rw [pow_add,Nat.mul_comm 6,pow_mul]
  exact ((Within.one a.subsets).pow 6).mul ((Within.one a.two).pow 15)

theorem fee : Within B (2 + 8 * ((H+1)*3*Full.cap m*(n+1)^4)) 20 :=
  Within.add a.two (Within.one a.two)
    ((Within.one (le_trans (by decide : 8 ≤ 60) a.room)).mul a.sites)

theorem overlap : Within B (60 * U₀ n + 8 * ((H+1)*3*Full.cap m*(n+1)^4)) 23 := by
  have hl : Nat.clog 2 (n+2) ≤ n+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hu : U₀ n ≤ B+B := by
    have := a.length
    have := a.room
    unfold U₀
    omega
  have hv : Within B (U₀ n) 3 := hu.trans (Within.add a.two (Within.one le_rfl) (Within.one le_rfl))
  exact Within.add a.two ((Within.one a.room).mul hv)
    ((Within.one (le_trans (by decide : 8 ≤ 60) a.room)).mul a.sites)

theorem packet (c : ℕ) : Within B (2^(c*2^m)) c := by
  rw [Nat.mul_comm c,pow_mul]
  exact Nat.pow_le_pow_left a.subsets c

end Allowance
end IntervalSums.Signed.Gram
