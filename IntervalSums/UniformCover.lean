/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBins
public import IntervalSums.UpperUniform

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical covers for endpoint comparisons

All four parameters are physical cuts, with exclusive upper ends.
Dyadic widths and grid origins are integers. The bounds below also
give the real interval for comparison with the geometric grid.
-/
namespace IntervalSums.Upper.Uniform
open Finset Classical
noncomputable section

def coverWidth (l u a b : ℕ) :=
  Grid.width (max ((u:ℝ)-l) ((b:ℝ)-a))

def coverLo (l u a b : ℕ) := ⌊Grid.origin (coverWidth l u a b) l⌋₊

def coverHi (l u a b : ℕ) :=
  ⌊Grid.origin (coverWidth l u a b) l + 2 * coverWidth l u a b⌋₊

def cover {J : Type} (weight : J → ℝ) (cut : J → ℕ) (count l u a b : ℕ) :
    Incidences J :=
  ⟨weight,cut,coverLo l u a b,coverHi l u a b,count⟩

theorem coverWidth_nat (l u a b : ℕ) : ∃ k : ℕ, (k:ℝ) = coverWidth l u a b := by
  refine ⟨2 ^ Grid.exponent (max ((u:ℝ)-l) ((b:ℝ)-a)),?_⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat,coverWidth,Grid.width]

theorem coverLo_eq (l u a b : ℕ) :
    (coverLo l u a b : ℝ) = Grid.origin (coverWidth l u a b) l := by
  obtain ⟨k,hk⟩ := coverWidth_nat l u a b
  unfold coverLo Grid.origin
  rw [← hk,← Nat.cast_mul,Nat.floor_natCast]

theorem coverHi_eq (l u a b : ℕ) :
    (coverHi l u a b : ℝ) =
      Grid.origin (coverWidth l u a b) l + 2 * coverWidth l u a b := by
  obtain ⟨k,hk⟩ := coverWidth_nat l u a b
  unfold coverHi
  rw [← coverLo_eq,← hk,← Nat.cast_two (R := ℝ),← Nat.cast_mul,← Nat.cast_add,
    Nat.floor_natCast]

theorem cover_bounds (l u a b : ℕ) :
    coverLo l u a b ≤ l ∧ u ≤ coverHi l u a b := by
  have hp : 0 < coverWidth l u a b := Grid.width_pos _
  obtain ⟨hl,hu⟩ := Grid.origin_bounds (Nat.cast_nonneg (α := ℝ) l) hp
  have he : (u:ℝ) - l ≤ coverWidth l u a b := (le_max_left _ _).trans (Grid.span_le_width _)
  constructor
  · rw [← Nat.cast_le (α := ℝ),coverLo_eq]
    exact hl
  rw [← Nat.cast_le (α := ℝ),coverHi_eq]
  linarith

theorem cover_inside {J : Type} (weight : J → ℝ) (cut : J → ℕ) (count l u a b t : ℕ)
    (ht : (cover weight cut count l u a b).inside t) :
    Grid.origin (coverWidth l u a b) l ≤ t ∧
    (t:ℝ) ≤ Grid.origin (coverWidth l u a b) l + 2 * coverWidth l u a b := by
  rw [← coverHi_eq,← coverLo_eq,Nat.cast_le,Nat.cast_le]
  exact ⟨ht.1,ht.2.le⟩

end
end IntervalSums.Upper.Uniform

