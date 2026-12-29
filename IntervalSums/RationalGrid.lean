/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPrepare
public import IntervalSums.Protocol

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational coordinates and dyadic grid widths

The dyadic exponent is a ceiling logarithm of the rounded-up span.
This works for zero or negative spans too, as can occur while
testing candidates that do not extend to an accepted derivation.
-/
namespace IntervalSums.Enumerate
open Scale.Rational Rounding

variable {n H : ℕ} {S A I Z : Type} [Fintype Z]

def coord (n : ℕ) (w : Z → ℚ) (cuts : Fin 3 → Z → ℕ) (t : ℕ) : ℚ :=
  (t : ℚ) + n / (∑ z, |w z|) * ∑ i, ∑ z, if cuts i z < t then |w z| else 0

def dyadic (x : ℚ) := Nat.clog 2 ⌈x⌉₊

def precision (m k : ℕ) := 2^m * (k+1)^2

theorem precision_pos (m k : ℕ) : 0 < precision m k := by unfold precision; positivity

theorem precision_eq (m k : ℕ) : precision m k = Prices.resolution m k := by
  unfold precision Prices.resolution cells
  rw [← Nat.ceil_natCast (R:=ℝ) (2^m * (k+1)^2)]
  push_cast
  rfl

theorem coord_eq (n : ℕ) (w : Z → ℚ) (cuts : Fin 3 → Z → ℕ) (t : ℕ) :
    (coord n w cuts t : ℝ) = Grid.coord n (fun z => w z) cuts t := by
  simp [coord, Grid.coord, Grid.massBelow, Grid.total, Rat.cast_sum, apply_ite Rat.cast]

theorem coord_ge (n : ℕ) (w : Z → ℝ) (cuts : Fin 3 → Z → ℕ) (t : ℕ) :
    (t:ℝ) ≤ Grid.coord n w cuts t := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Grid.total_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split <;> first | exact abs_nonneg _ | exact le_rfl)

theorem dyadic_eq (x : ℚ) : dyadic x = Grid.exponent x := by
  have hc (j : ℕ) : dyadic x ≤ j ↔ (x:ℝ) ≤ 2^j := by
    rw [dyadic,Nat.clog_le_iff_le_pow (by decide : 1 < 2),← ceil_cast,Nat.ceil_le]
    push_cast
    rfl
  exact le_antisymm ((hc _).mpr (Grid.span_le_width _))
    (Nat.find_min' _ ((hc _).mp le_rfl))

def heightWeight (h : Z → ℕ) (w : Z → ℚ) (e : ℕ) (z : Z) :=
  if h z = e then w z else 0

omit [Fintype Z] in
theorem heightWeight_eq (P : Instance n A S I Z) (L : Levels I H) (w : Z → ℚ) (e : ℕ) :
    (fun z => (heightWeight (RankData.level P L) w e z : ℝ)) =
      Prices.weight P L (fun z => w z) e := by
  funext z
  simp [heightWeight, Prices.weight, atHeight, apply_ite Rat.cast]

end IntervalSums.Enumerate

