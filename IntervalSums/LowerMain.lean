/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerAsymptotic
public import IntervalSums.Parity
public import IntervalSums.ThresholdRank

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Matching LP lower bound for clipped interval counts

The proof combines the expanding parity system, the comparison lifting
inequality, an explicit affine formulation reduction, and the parameter
choice. The constants are uniform over all normalized error exponents.
-/

namespace IntervalSums.Lower
open Mixed
noncomputable section

theorem matrix_family : MatrixFamily := by
  obtain ⟨D,hD,hs⟩ := exists_parity_system
  let d := D + 6
  refine ⟨d,by unfold d; omega,?_⟩
  intro k H hk hH
  have hn : 6 ≤ d*k := by
    exact (show 6 ≤ d by unfold d; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨E,φ,hE⟩ := hs (d*k) k hn (by omega)
    (Nat.mul_le_mul_right _ (show D ≤ d by unfold d; omega))
  refine ⟨E,hE.sound,?_⟩
  intro T _ F
  have hM : 0 < 64*(d*k) := by omega
  have h := matrix_lower hH hM E hE.upper φ hE.bound hE.positive hE.value T F
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h
  linarith

theorem matching_lower : MatchingLower := matrix_family.matching

/-- The matching lower bound with t = min(n,1/ε). -/
theorem threshold_lower :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → HardInstance p n ε ((2:ℝ) ^ (c * t * Real.log (2 + depth p n t))) :=
  matching_lower.min_error

end
end IntervalSums.Lower
