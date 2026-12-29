/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsGrid
public import IntervalSums.PacketLabelsRank
public import IntervalSums.PivotEstimate
public import IntervalSums.Blocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing a grid label to its full pivot count

We count the pivots below the argument, with equality included. This
convention gives an exact comparison with the integer rank bucket.
A wrong comparison on the original cell counts only when that cell
is ambiguous at the cut.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {a : ℕ}

theorem point_prefix (v : Fin (perfect a).size → ℝ)
    (hv : ∀ i j, (perfect a).leftOf i j → v i ≤ v j) (c : ℝ) :
    Band.prefix v c =
      ((point (Grid.dyadic (Nat.zero_le a) le_rfl) v c).val : ℝ) := by
  let G := Grid.dyadic (Nat.zero_le a) (le_refl a)
  let u := (point G v c).val
  have hu : u ≤ (perfect a).size := by
    have hu : u < 2^a := by simpa using (point G v c).isLt
    rw [perfect_size]
    omega
  have h (i : Fin (perfect a).size) : v i ≤ c ↔ (rankEquiv (perfect a) i).val < u := by
    let j := (rankEquiv (perfect a) i).val
    have hj : j+1 < 2^a / 2^0 := by
      have hh : j < (perfect a).size := (rankEquiv (perfect a) i).isLt
      rw [perfect_size] at hh
      simp only [pow_zero,Nat.div_one]
      omega
    have he : G.pivot (j+1) (Nat.succ_pos _) hj = i := by
      apply (rankEquiv (perfect a)).injective
      apply Fin.ext
      apply Nat.add_right_cancel (m := 1)
      rw [rankEquiv_apply,G.rank,Grid.stride,pow_zero,one_mul,
        Nat.div_self (Nat.two_pow_pos a),mul_one]
    have hm := (point_matches G v hv c).interior () (Nat.succ_pos _) hj
    change j+1 ≤ u ↔ v (G.pivot (j+1) (Nat.succ_pos _) hj) ≤ c at hm
    rw [he] at hm
    exact hm.symm
  unfold Band.prefix
  simp only [h]
  rw [Equiv.sum_comp (rankEquiv (perfect a)) (fun j => if j.val < u then (1:ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun j => if j < u then (1:ℝ) else 0),sum_boole]
  have he : {j ∈ range (perfect a).size | j < u} = range u := by
    ext j
    simp [mem_range]
    omega
  rw [he,card_range]

theorem prefix_diff (v w : Fin (perfect a).size → ℝ) (u : ℝ) :
    |Band.prefix v u - Band.prefix w u| ≤
      ∑ i, if v i ≤ u ↔ w i ≤ u then (0 : ℝ) else 1 := by
  rw [Band.prefix,Band.prefix,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hv : v i ≤ u <;> by_cases hw : w i ≤ u <;> simp [hv,hw]

end
end IntervalSums.Upper.NamedKey.GridFit
