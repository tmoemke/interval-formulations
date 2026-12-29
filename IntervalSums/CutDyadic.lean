/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational parameters for the counter tables

The executable definitions agree with the real parameters on all
rational inputs. Both fields interpret division by zero as zero.
-/

namespace IntervalSums.CutDyadic

def height (u : ℕ) := u.log2 + 1

def cover (x : ℚ) := Nat.clog 2 ⌈x⌉₊

def resolution (ε : ℚ) := cover (8/ε)

def level (u : ℕ) (s : ℚ) := cover (min s u)

def precision (K d : ℕ) (δ : ℚ) : ℕ := ⌈24 * (K : ℚ) / (δ/d)⌉₊

def copies {I : Type} [Fintype I] (ω : I → ℚ) (i : I) :=
  max 1 ⌈(Fintype.card I : ℚ) * (ω i / ∑ j, ω j)⌉₊

theorem ceil_eq (x : ℚ) : ⌈x⌉₊ = ⌈(x : ℝ)⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil (x : ℝ)
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil x

theorem height_eq (u : ℕ) : height u = CutParameters.height u := rfl

theorem cover_eq (x : ℚ) : cover x = CutParameters.cover (x : ℝ) := by
  rw [cover, ceil_eq, CutParameters.cover]

theorem resolution_eq (ε : ℚ) : resolution ε = CutParameters.resolution (ε : ℝ) := by
  rw [resolution, cover_eq, CutParameters.resolution]
  push_cast
  rfl

theorem level_eq (u : ℕ) (s : ℚ) : level u s = CutParameters.level u (s : ℝ) := by
  rw [level, cover_eq, CutParameters.level]
  push_cast
  rfl

theorem precision_eq (K d : ℕ) (δ : ℚ) :
    precision K d δ = ⌈24 * (K : ℝ) / ((δ : ℝ)/d)⌉₊ := by
  rw [precision, ceil_eq]
  push_cast
  rfl

theorem copies_eq {I : Type} [Fintype I] (ω : I → ℚ) :
    copies ω = CutLists.weights (fun i => (ω i : ℝ)) := by
  funext i
  rw [copies, ceil_eq, CutLists.weights, CutVector.copies]
  push_cast
  rfl

end IntervalSums.CutDyadic
