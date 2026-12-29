/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPrepare
public import IntervalSums.ScaleRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the compiled scale table

The executable units, levels and transformed scales all agree with
one reduction. Thus the original real-valued error estimates hold
simultaneously for all letters and all subintervals.
-/
namespace IntervalSums.Scale.Rational
open Finset
noncomputable section

variable {n : ℕ} {ε : ℚ} {ys : List ℚ}

structure Matches {S : Finset ℝ} (u : Table) (U : Reduction n S (ε:ℝ)) : Prop where
  height : u.height = U.H
  scale : ∀ x : ℚ, (u.scale x : ℝ) = U.scale x
  unit : ∀ x : ℚ, u.unit x = U.unit x
  level : ∀ x : ℚ, u.level x = Nat.clog 2 ⌈U.scale x⌉₊

theorem prepare_correct (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hne : ys ≠ [])
    (hy : ∀ y ∈ ys, 0 < y) :
    ∃ U : Reduction n (asSet ys) (ε:ℝ), Matches (prepare n ε ys) U := by
  have hp : 0 < (ε:ℝ) := by exact_mod_cast he
  have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ 8 * (n:ℝ) / (ε:ℝ) := (one_le_div hp).mpr (by linarith)
  have ne : (asSet ys).Nonempty := by
    obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil ys hne
    exact ⟨y,mem_asSet.mpr ⟨y,h,rfl⟩⟩
  have pos (x : ℝ) (hx : x ∈ asSet ys) : 0 < x := by
    obtain ⟨y,h,rfl⟩ := mem_asSet.mp hx
    exact_mod_cast hy y h
  let U := Reduction.ofCompression hn hp hp' ne pos (compression hR ne pos)
  have hu (x : ℚ) : ((prepare n ε ys).scale x : ℝ) = U.scale x := scale_eq x
  refine ⟨U, height_eq,hu,?_,?_⟩
  · intro x
    change ⌊(prepare n ε ys).scale x⌋₊ = ⌊U.scale x⌋₊
    rw [← hu,floor_cast]
  · intro x
    rw [Table.level,← hu,ceil_cast]

variable {S A I Z : Type} [Fintype I] [Nonempty I] (P : Instance n A S I Z)

/-- Only rational query data are supplied to the executable routine. -/
theorem for_instance (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (q : I → ℚ)
    (hq : ∀ i, (q i : ℝ) = (P.query i).scale) (is : List I) (hall : ∀ i, i ∈ is) :
    ∃ U : Reduction n (scales P) (ε:ℝ), Matches (prepare n ε (is.map q)) U := by
  have heq : scales P = asSet (is.map q) := by
    ext x
    rw [scales,mem_image,mem_asSet]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨q i,List.mem_map.mpr ⟨i,hall i,rfl⟩,hq i⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨i,mem_univ _,(hq i).symm⟩
  rw [heq]
  refine prepare_correct hn he he' ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty I›
    intro hz
    have hh : q i ∈ is.map q := List.mem_map.mpr ⟨i,hall i,rfl⟩
    rw [hz] at hh
    exact List.not_mem_nil hh
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact_mod_cast (show 0 < (q i : ℝ) by rw [hq]; exact (P.query i).pos)

end
end IntervalSums.Scale.Rational
