/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorBuild
public import IntervalSums.ComparisonBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a refined cell from a fixed-width number

The decoder saturates at the final grid index. This makes its value
monotone and bounded on the entire comparison alphabet, including unused
codes. On a mark inside the cell it recovers the actual refined origin
whenever the alphabet has enough bits.
-/
namespace IntervalSums.Anchor.Subdivision
noncomputable section

def position (c : Cell) (k d : ℕ) (u : Comparison.Number d) : ℝ :=
  c.lo + (min u.val (2^k-1) : ℕ) * (c.width / 2^k)

theorem position_mono (c : Cell) (k d : ℕ) : Monotone (position c k d) := by
  intro u v huv
  unfold position
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_min (show u.val ≤ v.val from huv) le_rfl))
    (div_nonneg c.nonneg (by positivity))) _

theorem position_bounds (c : Cell) (k d : ℕ) (u : Comparison.Number d) :
    c.lo ≤ position c k d u ∧ position c k d u ≤ c.lo + c.width := by
  have hw : 0 ≤ c.width / 2^k := div_nonneg c.nonneg (by positivity)
  have hn : ((min u.val (2^k-1) : ℕ) : ℝ) ≤ 2^k := by
    exact_mod_cast (min_le_right u.val (2^k-1)).trans (Nat.sub_le _ _)
  have h := mul_le_mul_of_nonneg_right hn hw
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw),add_le_add_right h _⟩

def raw (c : Cell) (k d : ℕ) (v : ℝ) : Comparison.Number d :=
  ⟨min (Grid.cell c.lo (c.width / 2^k) v) (2^d-1),by
    have : 0 < (2:ℕ)^d := by positivity
    omega⟩

theorem raw_mono (c : Cell) (k d : ℕ) : Monotone (raw c k d) := by
  intro v w hvw
  exact Fin.mk_le_mk.mpr (min_le_min (Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hvw c.lo)
      (div_nonneg c.nonneg (by positivity)))) le_rfl)

theorem raw_spec (c : Cell) (k d : ℕ) (v : ℝ) (hw : 0 < c.width) (hk : k ≤ d)
    (hv : c.Contains v) : position c k d (raw c k d v) = (refineCell c k v).lo := by
  have hi := grid_index (k := k) hw hv
  have hd : (2:ℕ)^k ≤ 2^d := Nat.pow_le_pow_right (by decide) hk
  have h₁ : Grid.cell c.lo (c.width / 2^k) v ≤ 2^d-1 := by omega
  have h₂ : Grid.cell c.lo (c.width / 2^k) v ≤ 2^k-1 := by omega
  simp only [position,raw,min_eq_left h₁,min_eq_left h₂,refineCell,Grid.rounded]

theorem position_zero (c : Cell) (d : ℕ) (u : Comparison.Number d) :
    position c 0 d u = c.lo := by simp [position]

end
end IntervalSums.Anchor.Subdivision
