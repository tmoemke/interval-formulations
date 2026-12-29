/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalGrid
public import IntervalSums.GridEquality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite names of the grids used by the local checker

A grid name is absent or consists of two natural numbers, the width
exponent and the origin in units of that width. Comparing names
decides equality even at positions beyond the physical word.
-/
namespace IntervalSums.Enumerate
open Scale.Rational Rounding Packets Protocol Geometry

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

structure Coordinates (P : Instance n A S I Z) (L : Levels I H) (w : Z → ℝ) where
  eval : ℕ → ℕ → ℚ
  correct : ∀ h t, (eval h t : ℝ) = Grid.coord n (Prices.weight P L w h) (cuts P) t

def coordinates (h : Z → ℕ) (f : Fin 3 → Z → ℕ) (v : Z → ℚ)
    (hh : h = RankData.level P L) (hf : f = cuts P) (hv : (fun z => (v z : ℝ)) = w) :
    Coordinates P L w where
  eval e := coord n (heightWeight h v e) f
  correct e t := by rw [coord_eq,hh,hf,heightWeight_eq,hv]

def originName (T : ℕ → ℚ) (l u : ℕ) : Option (ℕ × ℕ) :=
  let s := dyadic (T (u-1+1) - T l)
  some (s,⌊T l / 2^s⌋₊)

def headerName (T : ℕ → ℚ) (l : ℕ) : Header n → Option (ℕ × ℕ)
  | none => none
  | some (s,b) => some (s.val,⌊T l / 2^s.val⌋₊ - (if b then 1 else 0))

def lookup (T : ℕ → ℚ) (R : ℕ) : Option (ℕ × ℕ) → ℕ → ℕ
  | none => fun _ => 0
  | some (s,j) => fun v => ⌊(T v - j * (2:ℚ)^s) / ((2:ℚ)^s / R)⌋₊

theorem lookup_eq (T : ℕ → ℚ) (R : ℕ) (g : Option (ℕ × ℕ)) :
    lookup T R g = reader (fun t => T t) R g := by
  rcases g with _|⟨s,j⟩
  · rfl
  funext t
  simp only [lookup]
  rw [← floor_cast]
  push_cast
  rfl

namespace Coordinates
variable (C : Coordinates P L w)

def name (b : Tag n m) (e l k d : ℕ) :=
  headerName (C.eval (e+d-k)) l (getHeader b k d)

theorem grid_eq (b : Tag n m) (e l k d : ℕ) :
    grid P L w b e l k d =
      reader (Grid.coord n (Prices.weight P L w (e+d-k)) (cuts P)) (precision m k)
        (C.name b e l k d) := by
  unfold grid gridRead name
  rw [precision_eq]
  rcases getHeader b k d with _|⟨s,j⟩
  · rfl
  rw [headerName,← floor_cast]
  push_cast
  rw [C.correct]
  rfl

theorem origin_eq (m e l u k : ℕ) :
    readCell P (Prices.weight P L w (e-k)) (Prices.resolution m k) l (u-1) =
      reader (Grid.coord n (Prices.weight P L w (e-k)) (cuts P)) (precision m k)
        (originName (C.eval (e-k)) l u) := by
  unfold originName
  simp only [dyadic_eq, Rat.cast_sub, C.correct,precision_eq]
  rw [← floor_cast]
  push_cast
  rw [C.correct]
  rfl

theorem eval_eq (b : Tag n m) (e l k d : ℕ) :
    lookup (C.eval (e+d-k)) (precision m k) (C.name b e l k d) =
      grid P L w b e l k d := by
  rw [lookup_eq,C.grid_eq b]
  simp only [C.correct]

end Coordinates
end IntervalSums.Enumerate

