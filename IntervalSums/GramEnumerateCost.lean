/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prefilter candidate budget of the sparse row enumerator

The count includes duplicate request sets, rejected forest descriptions,
unused walk proposals and all comparison tapes before request compression.
At zero budget the enumeration produces the unique empty row directly.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band Comparison.Pivot Upper
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {a s P k b : ℕ}

def proposalCount (a D s b U : ℕ) :=
  if s = 0 then 1 else
    (Enumerate.rows ((perfect a).size+1) s).entries.length *
    (codes a D (picks s b) b).entries.length *
    (Enumerate.Walks.codes (perfect a).size (walks s b) (picks s b)).entries.length *
    (Fintype.card (Comparison.Code (Comparison.steps U)))^(walks s b)

theorem choices {q R h T : ℕ} {l : Fin q → ℕ} (hl : (∑ i, l i) ≤ R) :
    Fintype.card (↥(Comparison.Batch.Budget.active R l) → ↥(Comparison.requests h T)) ≤
      (Fintype.card (Comparison.Code T))^R := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
  have hc : (Comparison.requests h T).card ≤ Fintype.card (Comparison.Code T) :=
    card_image_le.trans (card_univ.le)
  exact (Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right (Fintype.card_pos)
    ((Comparison.Batch.Budget.active_card l).trans hl))

theorem proposals_le (B : Allocation a) (P k : ℕ) :
    proposalCount a (D P k) B.selected B.excess (U P k) ≤ 2^(3*B.envelope P k) := by
  by_cases hs : B.selected = 0
  · rw [proposalCount,if_pos hs]
    exact Nat.one_le_two_pow
  rw [proposalCount,if_neg hs]
  have hs' := Nat.pos_of_ne_zero hs
  have ha : (perfect a).size+1 = 2^a := by
    rw [perfect_size]
    exact Nat.sub_add_cancel (Nat.two_pow_pos a)
  have he := Enumerate.Keys.candidates
    (ha.trans_le (perfect_scale B hs').enough)
  have hd := code_count (D := D P k) (z := width P k) a B.pivots B.excess
    (hs'.trans_le B.selected_le) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hw := Enumerate.Walks.code_count B.walks
    (show (perfect a).size ≤ B.pivots*2^B.excess from
      (Nat.le_succ _).trans (ha.trans_le (B.covered hs')))
  have ht := Nat.pow_le_pow_left (Comparison.code_card (Comparison.steps (U P k))) B.walks
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul he hd) hw) ht).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hc : B.pivots*(B.excess+3) ≤ Description.bits a B.pivots B.excess (width P k) :=
    (Nat.mul_le_mul_left _ (show B.excess+3 ≤ 4*B.excess+8*width P k+14 by omega)).trans
      (Nat.le_add_right _ _)
  have hk : B.selected + B.selected + B.excess*B.selected ≤
      B.pivots*(B.excess+3) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ B.selected_le)
    rw [Nat.mul_add,Nat.mul_comm B.selected B.excess]
    omega
  have hr : B.walks ≤ (36*Comparison.steps (U P k)+11) * B.walks :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [Allocation.envelope,request,mul_comm B.walks]
  omega

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
