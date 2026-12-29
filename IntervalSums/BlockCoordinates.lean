/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockOrigin
public import IntervalSums.RankData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coordinates for all the heights present at one tuple

The two anchors of a query have separate incidences of the same weight.
All the positions at one height use the same coordinate system, computed
before an objective is chosen. Zero-mass heights use physical cuts.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions
open Finset Classical Anchor
noncomputable section

variable {n H m e : ℕ} {I Ω : Type} [Fintype I]

structure Heights (n : ℕ) (I : Type) (H : ℕ) where
  query : I → Query n
  levels : Levels I H
  μ : I → ℝ
  nonneg : ∀ i, 0 ≤ μ i
  weighted : EndpointMode

namespace Heights
variable (d : Heights n I H) (h : ℕ)

def mass := ∑ i, if d.levels.height i = h then d.μ i else 0

def weight (j : I × Bool) :=
  if d.levels.height j.1 = h then d.μ j.1 else 0

def anchor (j : I × Bool) : ℕ :=
  if j.2 then (d.query j.1).b.val else (d.query j.1).a.val

theorem total : Grid.total (d.weight h) = 2 * d.mass h := by
  unfold Grid.total
  rw [Fintype.sum_prod_type,mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : d.levels.height i = h <;>
    simp [weight,he,abs_of_nonneg (d.nonneg i),two_mul]

def T (t : ℕ) :=
  if d.weighted = true ∧ 0 < d.mass h then
    coord n (d.mass h) (d.weight h) d.anchor t
  else (t:ℝ)

theorem separated : Separated (d.T h) := by
  by_cases he : d.weighted = true ∧ 0 < d.mass h
  · intro t
    simpa only [T,if_pos he] using coord_sep n (d.mass h) (d.weight h) d.anchor he.2 t
  intro t
  simp [T,he]

theorem start : d.T h 0 = 0 := by simp [T]

theorem stop (hn : 0 < n) : d.T h (n+1) ≤ 5*n := by
  unfold T
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  split
  · rename_i he
    have := coord_end n (d.mass h) (d.weight h) d.anchor hn he.2 (d.total h).le
    linarith
  push_cast
  linarith

theorem tied_weight (hn : 0 < n) (hw : d.weighted = true) (hp : 0 < d.mass h) (c : Cell) :
    (∑ j, if c.Entire (d.T h) (d.anchor j) then |d.weight h j| else 0) ≤
      d.mass h * c.width / n := by
  have he : d.T h = coord n (d.mass h) (d.weight h) d.anchor :=
    funext fun _ => if_pos ⟨hw,hp⟩
  rw [he]
  exact entire_weight n (d.mass h) (d.weight h) d.anchor hn hp c

variable (level ref : Fin e → Source m → ℕ)
    (block : Ω → ∀ b i, Option (Touching n i.1 (ref b i)))

def placement (hn : 0 < n) : Placement n m e Ω where
  mode := d.weighted
  height := level
  coord b i := d.T (level b i)
  sep b i := d.separated (level b i)
  zero b i := (d.start (level b i)).ge
  stop b i := d.stop (level b i) hn
  ref := ref
  block := block

end Heights
end
end IntervalSums.Upper.NamedKey.ExpandedPositions
