/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawPrefix
public import IntervalSums.PhysicalRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Raw labels and the exact rank bucket

Both raw and exact labels count all internal thresholds, before
the common resolution is imposed. Rounding them down to a common
resolution can increase their distance by at most one label.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Anchor.Subdivision Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {a l : ℕ}

def pivotCount (v : Fin (perfect a).size → ℝ) (u : ℝ) : ℕ :=
  ∑ i, if v i ≤ u then 1 else 0

theorem pivotCount_cast (v : Fin (perfect a).size → ℝ) (u : ℝ) :
    (pivotCount v u : ℝ) = Band.prefix v u := by
  simp [pivotCount,Band.prefix]

theorem point_count (v : Fin (perfect a).size → ℝ)
    (hv : ∀ i j, (perfect a).leftOf i j → v i ≤ v j) (c : ℝ) (hl : l ≤ a) :
    (point (Grid.dyadic (Nat.zero_le l) hl) v c).val =
      pivotCount v c / (2^a / 2^l) := by
  have he : pivotCount v c = (point (Grid.dyadic (Nat.zero_le a) le_rfl) v c).val :=
    Nat.cast_injective (R := ℝ) ((pivotCount_cast v c).trans (point_prefix v hv c))
  rw [point_full _ v hv,he]
  exact Nat.div_one _

theorem bucket_count (h r : ℕ) (hl : l ≤ a) :
    Target.bucket (2^l) h r = Target.bucket (2^a) h r / (2^a / 2^l) := by
  have he : 2^l ∣ (2:ℕ)^a := Nat.pow_dvd_pow _ hl
  have hs : 0 < (2:ℕ)^a / 2^l := Nat.div_pos (Nat.pow_le_pow_right (by decide) hl) (by positivity)
  unfold Target.bucket
  rw [Nat.div_div_eq_div_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← Nat.mul_div_cancel' he]
  rw [Nat.mul_right_comm,Nat.mul_div_mul_right _ _ hs]

theorem pivot_ambiguity {n H D f : ℕ} {c : Anchor.Cell} (R : RankData n H) (h : ℕ)
    (t : Fin (n+1)) {T : ℕ → ℝ} (ht : Anchor.Separated T)
    (W : Witness (coords (R.block h (R.index h t)) a T) D a (Anchor.localBits D) f
      (perfect a).size (2^f) c) :
    |(pivotCount W.positions (T t.val) : ℝ) - Target.bucket (2^a) h (R.r t)| ≤
      (W.toBlockDescription.ambiguous t.val : ℝ) := by
  let B := R.block h (R.index h t)
  let V := W.toBlockDescription
  have ha := (R.mem_block (R.index_mem h t) t).mpr rfl
  have he : B.count (2^a) t.val - 1 = Target.bucket (2^a) h (R.r t) := by
    rw [Marks.Block.count_eq _ (Nat.two_pow_pos _) ha,Nat.add_sub_cancel]
    rw [R.block_rank (R.index_mem h t),R.block_width,R.block_origin,
      Target.bucket,Nat.mod_eq_sub_mul_div,Nat.mul_comm (2^h : ℕ)]
    rfl
  rw [← he,← Rounding.internal_marks B (Nat.two_pow_pos _) ha,pivotCount_cast]
  have hv : Band.prefix W.positions (T t.val) = Band.prefix (fun i : Fin (perfect a).size =>
      (V.cells ((perfect a).orderAt 0 i)).lo) (T t.val) := rfl
  rw [hv]
  rw [perfect_prefix a (fun i => (V.cells i).lo)]
  unfold Anchor.BlockDescription.ambiguous Anchor.ambiguity
  rw [← sum_sub_distrib,← sum_boole]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  by_cases hm : B.mark (2^a) (i+1) ≤ t.val ↔ (V.cells i).lo ≤ T t.val
  · simp [hm]; split <;> simp
  rw [if_pos (Anchor.rounded_wrong ht (V.placed i hi) hm)]
  split_ifs <;> norm_num

end
end IntervalSums.Upper.NamedKey.GridFit
