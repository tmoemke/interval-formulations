/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCells
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Quantile bins for the refined local positions

For one refined leaf the index type A enumerates the certified anchor
incidences used in that leaf, with both ends counted when appropriate.
We bound the whole union of disagreements inside any bin.
-/

namespace IntervalSums.Anchor.Quantile
open Finset
noncomputable section

variable {A : Type} [Fintype A] (α t : A → ℝ)

def prefixMass (y : ℝ) : ℝ := ∑ a, if t a < y then |α a| else 0

def bin (m : ℕ) (y : ℝ) : ℕ :=
  min (m - 1) ⌊(m : ℝ) * prefixMass α t y / Grid.total α⌋₊

theorem prefix_nonneg (y : ℝ) : 0 ≤ prefixMass α t y := by
  apply sum_nonneg
  intro i _
  split <;> simp [abs_nonneg]

theorem prefix_le (y : ℝ) : prefixMass α t y ≤ Grid.total α := by
  apply sum_le_sum
  intro i _
  split <;> simp [abs_nonneg]

theorem prefix_mono : Monotone (prefixMass α t) := by
  intro x y hxy
  apply sum_le_sum
  intro a _
  by_cases h : t a < x
  · simp [h, h.trans_le hxy]
  · rw [if_neg h]; split <;> simp [abs_nonneg]

theorem bin_mono (m : ℕ) : Monotone (bin α t m) := by
  intro x y hxy
  exact min_le_min le_rfl (Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prefix_mono α t hxy) (Nat.cast_nonneg _))
    (Grid.total_nonneg α)))

theorem bin_lt {m : ℕ} (hm : 0 < m) (y : ℝ) : bin α t m y < m :=
  (min_le_left _ _).trans_lt (by omega)

theorem width {m : ℕ} (hm : 0 < m) {x y : ℝ} (h : bin α t m x = bin α t m y) :
    prefixMass α t y - prefixMass α t x ≤ Grid.total α / m := by
  have hw := Grid.total_nonneg α
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, zero_div]
    linarith [prefix_nonneg α t x, prefix_le α t y]
  let r := fun z => (m : ℝ) * prefixMass α t z / Grid.total α
  have hl : (bin α t m x : ℝ) ≤ r x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le
      (div_nonneg (mul_nonneg hm'.le (prefix_nonneg α t x)) hp.le))
  have hr : r y ≤ (bin α t m y : ℝ) + 1 := by
    unfold bin
    rw [Nat.cast_min, ← min_add_add_right]
    apply le_min
    · rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      unfold r
      rw [div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (prefix_le α t y) hm'.le
    · exact (Nat.lt_floor_add_one _).le
  rw [h] at hl
  have hdiff : r y - r x ≤ 1 := by linarith
  unfold r at hdiff
  rw [← sub_div, div_le_iff₀ hp] at hdiff
  rw [le_div_iff₀ hm']
  linarith

open Classical in
theorem disagreement_union {m : ℕ} (hm : 0 < m) (Y : Finset ℝ)
    (hy : ∀ x ∈ Y, ∀ y ∈ Y, bin α t m x = bin α t m y) :
    (∑ a, if ∃ x ∈ Y, ∃ y ∈ Y, ¬ (x ≤ t a ↔ y ≤ t a) then |α a| else 0) ≤
      Grid.total α / m := by
  rcases Y.eq_empty_or_nonempty with h0 | hn
  · simp [h0]; exact div_nonneg (Grid.total_nonneg α) (Nat.cast_nonneg _)
  let l := Y.min' hn
  let u := Y.max' hn
  apply le_trans _ (width α t hm (hy l (min'_mem _ _) u (max'_mem _ _)))
  unfold prefixMass
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  by_cases h : ∃ x ∈ Y, ∃ y ∈ Y, ¬ (x ≤ t a ↔ y ≤ t a)
  · rw [if_pos h]
    obtain ⟨x, hx, y, hy', he⟩ := h
    have hl : l ≤ t a := le_of_not_gt fun h' => he (iff_of_false
      (h'.trans_le (min'_le _ _ hx)).not_ge (h'.trans_le (min'_le _ _ hy')).not_ge)
    have hu : t a < u := lt_of_not_ge fun h' => he (iff_of_true
      ((le_max' _ _ hx).trans h') ((le_max' _ _ hy').trans h'))
    rw [if_pos hu, if_neg hl.not_gt, sub_zero]
  · rw [if_neg h]
    by_cases h' : t a < l
    · have hle : l ≤ u := min'_le _ _ (max'_mem Y hn)
      rw [if_pos h', if_pos (h'.trans_le hle), sub_self]
    · rw [if_neg h', sub_zero]; split <;> simp [abs_nonneg]

/-- Every nonempty bin has a smallest endpoint. This choice preserves
the order of the represented endpoints. -/
theorem representatives (m : ℕ) (Y : Finset ℝ) :
    ∃ repr : ℝ → ℝ, (∀ x ∈ Y, repr x ∈ Y ∧ bin α t m (repr x) = bin α t m x ∧
      ∀ y ∈ Y, bin α t m y = bin α t m x → repr x ≤ y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → repr x ≤ repr y := by
  classical
  have hh (x : ℝ) : ∃ z, x ∈ Y → z ∈ Y ∧ bin α t m z = bin α t m x ∧
      ∀ y ∈ Y, bin α t m y = bin α t m x → z ≤ y := by
    by_cases hx : x ∈ Y
    · let S := Y.filter fun y => bin α t m y = bin α t m x
      have hs : S.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      have hz := mem_filter.mp (min'_mem S hs)
      exact ⟨S.min' hs, fun _ => ⟨hz.1, hz.2, fun _ hy h => min'_le _ _ (mem_filter.mpr ⟨hy,h⟩)⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose r hr using hh
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  rcases (bin_mono α t m hxy).eq_or_lt with he | hl
  · exact (hr x hx).2.2 _ (hr y hy).1 ((hr y hy).2.1.trans he.symm)
  · rw [← (hr x hx).2.1, ← (hr y hy).2.1] at hl
    exact le_of_not_gt fun hg => hl.not_ge (bin_mono α t m hg.le)

end
end IntervalSums.Anchor.Quantile
