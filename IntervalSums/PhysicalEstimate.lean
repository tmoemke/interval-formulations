/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotEstimate
public import IntervalSums.PhysicalRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted error of the decoded physical rank

Each seed has unit total transcript mass. We keep the sum over seeds
unnormalized. The comparison contribution is at most two rank steps
per unit weight. The subdivision costs one more step plus the ambiguity
at the queried cut, which vanishes under the physical scale bound.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Finset Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {B : Marks.Block} {a D f U : ℕ} {T : ℕ → ℝ} {c : Cell}
    (W : Witness (coords B a T) D a (localBits D) f (perfect a).size (2^f) c)
    (ht : Separated T) {I : Type} [Fintype I] (α : I → ℝ) (cut : I → ℕ)
    (hd : localBits D + 10 ≤ U) (hn : D^4 ≤ U) (h : 0 < U)

include hd hn in
theorem estimate_bound :
    let hz := coords_mono B a ht
    (∑ t : Seed U h, ∑ y, W.prob hz α (T ∘ cut) t y *
      ∑ j, |α j| * |Anchor.estimate B (2^a) T W.toBlockDescription.cells (cut j) -
        pivotEstimate B a (W.decoded hz α (T ∘ cut) t y) (T (cut j))|) ≤
      Fintype.card (Seed U h) * (2 * (B.width / (2 : ℝ)^a) * Grid.total α) := by
  intro hz
  have he (j) : Anchor.estimate B (2^a) T W.toBlockDescription.cells (cut j) =
      pivotEstimate B a W.positions (T (cut j)) :=
    Band.estimate_eq B a T W.toBlockDescription.cells (cut j)
  have hb := mul_le_mul_of_nonneg_left (W.mismatch_bound hz α (T ∘ cut) hd hn h)
    (by positivity : 0 ≤ B.width / (2 : ℝ)^a)
  refine le_trans ?_ (hb.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm (B.width / (2 : ℝ)^a)]
  refine mul_le_mul_of_nonneg_left ?_ (W.prob_nonneg hz α (T ∘ cut) t y)
  simp_rw [he]
  exact Band.estimate_bound B a α (T ∘ cut) W.positions (W.decoded hz α (T ∘ cut) t y)

variable (hc : ∀ j, α j ≠ 0 → B.lo ≤ cut j ∧ cut j ≤ B.hi)

include ht hc in
private theorem subdivision_error :
    (∑ j, |α j| * |(B.rank (cut j) : ℝ) -
      Anchor.estimate B (2^a) T W.toBlockDescription.cells (cut j)|) ≤
      (B.width / (2 : ℝ)^a) * (Grid.total α +
        ∑ j, |α j| * (W.toBlockDescription.ambiguous (cut j) : ℝ)) := by
  rw [Grid.total,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : α j = 0
  · simp [hj]
  rw [abs_sub_comm]
  have he := W.toBlockDescription.error ht (hc j hj)
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

include hd hn hc in
/-- Only cuts with nonzero weight have to lie in the rank block. -/
theorem rank_bound :
    let hz := coords_mono B a ht
    (∑ t : Seed U h, ∑ y, W.prob hz α (T ∘ cut) t y *
      ∑ j, |α j| * |(B.rank (cut j) : ℝ) -
        pivotEstimate B a (W.decoded hz α (T ∘ cut) t y) (T (cut j))|) ≤
      Fintype.card (Seed U h) * ((B.width / (2 : ℝ)^a) * (3 * Grid.total α +
        ∑ j, |α j| * (W.toBlockDescription.ambiguous (cut j) : ℝ))) := by
  intro hz
  have he := W.estimate_bound ht α cut hd hn h
  have hs := mul_le_mul_of_nonneg_left (W.subdivision_error ht α cut hc)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Seed U h)))
  refine le_trans ?_ ((add_le_add hs he).trans_eq (by ring))
  rw [← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← one_mul (∑ j, |α j| * |(B.rank (cut j) : ℝ) -
    Anchor.estimate B (2^a) T W.toBlockDescription.cells (cut j)|),
    ← W.prob_total hz α (T ∘ cut) t,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (W.prob_nonneg hz α (T ∘ cut) t y)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (abs_nonneg _)

include hd hn hc in
theorem physical_rank_bound (hD : 2 ≤ D) (hg : (2 : ℝ)^f / 2^a ≤ (2 : ℝ)^(D-2)) :
    let hz := coords_mono B a ht
    (∑ t : Seed U h, ∑ y, W.prob hz α (T ∘ cut) t y *
      ∑ j, |α j| * |(B.rank (cut j) : ℝ) -
        pivotEstimate B a (W.decoded hz α (T ∘ cut) t y) (T (cut j))|) ≤
      Fintype.card (Seed U h) * (3 * (B.width / (2 : ℝ)^a) * Grid.total α) := by
  have hz := W.toBlockDescription.physical_exact ht hD (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg)
  refine (W.rank_bound ht α cut hd hn h hc).trans_eq ?_
  simp only [hz,Nat.cast_zero,mul_zero,sum_const_zero,add_zero]
  ring

end
end IntervalSums.Anchor.Subdivision.Witness
