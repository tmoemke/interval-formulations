/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed measures on the Boolean cube

A cylinder specifies the bits at a subset of the positions. Each
specified position stores "some b". The others store "none".
-/
namespace IntervalSums.Lower
noncomputable section
open Classical Finset

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Pattern (m : ℕ) := Fin m → Option Bool

variable {m : ℕ}

def arity (σ : Pattern m) := (univ.filter fun i => σ i ≠ none).card

def Fits (σ : Pattern m) (z : Bits m) := ∀ i b, σ i = some b → z i = b

def cylinder (φ : Bits m → ℝ) (σ : Pattern m) :=
  ∑ z, if Fits σ z then φ z else 0

def PositiveTo (φ : Bits m → ℝ) (k : ℕ) :=
  ∀ σ : Pattern m, arity σ ≤ k → 0 ≤ cylinder φ σ

end
end IntervalSums.Lower
