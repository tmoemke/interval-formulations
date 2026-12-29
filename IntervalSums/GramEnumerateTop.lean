/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateCoverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Candidate bound for a full-resolution raw row

The full reader uses a shorter forest tape than the general sparse
reader at the same allocation. Both fit the same proposal budget.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band Comparison.Pivot Upper
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {a u v : ℕ}

theorem codes_mono (a D b : ℕ) (hu : u ≤ v) :
    (codes a D u b).entries.length ≤ (codes a D v b).entries.length := by
  have ht : Description.lengthBound a u b ≤ Description.lengthBound a v b := by
    unfold Description.lengthBound nodeBound
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ hu)
        (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ hu))))) hu) _
  rw [Enumeration.length,Enumeration.length]
  simp only [Code,Description.Tape,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht)
    (Nat.pow_le_pow_right Fintype.card_pos hu)

def topCount (a D U : ℕ) :=
  (Enumerate.rows ((perfect a).size+1) (2^a)).entries.length *
    (codes a D (2^a) 0).entries.length *
    (Enumerate.Walks.codes (perfect a).size (walks (2^a) 0) (picks (2^a) 0)).entries.length *
    (Fintype.card (Comparison.Code (Comparison.steps U)))^(walks (2^a) 0)

theorem top_card (c : Cell) (a D d f U : ℕ) (hD : 0 < D) :
    Nat.card (Row a D d f c.real (2^a) 0 U) ≤ topCount a D U :=
  rows_candidates c a D d f (2^a) 0 U (2^a) (fun K _ =>
    (card_le_univ _).trans (by rw [Fintype.card_fin,perfect_size]; exact Nat.sub_le ..))
    (Nat.two_pow_pos a) hD (by simp)

theorem top_proposals (B : Allocation a) (P k : ℕ) (hs : B.selected = 2^a) :
    topCount a (D P k) (U P k) ≤ 2^(3*B.envelope P k) := by
  apply le_trans _ (proposals_le B P k)
  have he : B.excess = 0 := by
    rw [Allocation.excess,hs,Nat.log_pow (by decide : 1 < 2),Nat.sub_self]
  rw [proposalCount,hs,he,if_neg (Nat.two_pow_pos a).ne',topCount]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (codes_mono a (D P k) 0 (Nat.le_mul_of_pos_right _ (by decide : 0 < 0+2)))))

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
