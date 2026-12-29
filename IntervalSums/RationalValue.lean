/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational evaluation of a candidate correction

Use one common meeting grid for all three positions. Invalid slots are
given value zero, even if the proposed tuple never occurs in a legal tree.
-/
namespace IntervalSums.Enumerate.PriceData
open Finset Geometry

variable {n H : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

def correction (z : Z) (p : Part) (x y : ℚ) : ℚ :=
  let f := D.score z
  match p with
  | .left => f x 1 - f 1 1
  | .right => f 1 y - f 1 1
  | .joint => f x y - f x 1 - f 1 y + f 1 1

theorem correction_eq (z : Z) (p : Part) {x y : ℚ}
    (hx : x ∈ Set.Icc (0:ℚ) 1) (hy : y ∈ Set.Icc (0:ℚ) 1) :
    (D.correction z p x y : ℝ) = (P.addr z).score.correction p x y := by
  have h1 : (1:ℚ) ∈ Set.Icc (0:ℚ) 1 := ⟨zero_le_one,le_rfl⟩
  cases p <;> simp only [correction,Score.correction,Rat.cast_add,Rat.cast_sub,
    D.score_eq z x y hx hy,D.score_eq z x 1 hx h1,D.score_eq z 1 y h1 hy,
    D.score_eq z 1 1 h1 h1,Rat.cast_one]

def localValue (l r h k q : ℕ) (p : Fin 96) (z : Z) (t : Tests) : ℚ :=
  let R := estimate h k q p t
  let s := D.scale z
  if D.passes l r k q p z t then
    D.correction z (get k 0 p).part (answer s (R 0) (R 1)) (answer s (R 1) (R 2))
  else 0

theorem localValue_eq (l r h k q : ℕ) (p : Fin 96) (z : Z) (t : Tests) :
    (D.localValue l r h k q p z t : ℝ) =
      Geometry.localValue P L l r h k q p z (fun i a => t i a) := by
  classical
  dsimp only [localValue,Geometry.localValue]
  rw [apply_ite Rat.cast]
  refine if_congr (D.passes_eq l r k q p z t) ?_ Rat.cast_zero
  rw [D.correction_eq _ _ (answer_mem ..) (answer_mem ..)]
  simp only [answer_eq,estimate_eq,D.scale_eq]


variable [Fintype Z]

def test (h R l r : ℕ) (z : Z) (i : Fin 3) (v : ℕ) : Bool :=
  let T := D.coords.eval h
  let g := (2:ℚ)^dyadic (T (r+1) - T l)
  decide ((⌊T l/g⌋₊:ℚ)*g + v * (g/R) ≤ T (D.cuts i z))

theorem test_eq (h R l r : ℕ) (z : Z) (i : Fin 3) (v : ℕ) :
    D.test h R l r z i v = true ↔ Geometry.test P (Prices.weight P L w h) R z l r i v := by
  simp only [test,decide_eq_true_eq,Geometry.test]
  rw [← Rat.cast_le (K := ℝ), ← Scale.Rational.floor_cast]
  simp only [dyadic_eq]
  push_cast
  simp only [D.coords.correct,D.cuts_eq,Grid.origin,Grid.width]

def bill (m e l r : ℕ) (f : Prices.Report) (z : Z) (k : ℕ) (p : Fin 96) : ℚ :=
  let h := D.level z
  let t : Tests := fun i a => D.test h (precision m k) l r z i (f k p i a)
  if e = h+k then D.localValue l r h k (Full.resolution m k) p z t else 0

theorem bill_eq (m e l r : ℕ) (f : Prices.Report) (z : Z) (k : ℕ) (p : Fin 96) :
    (D.bill m e l r f z k p : ℝ) = Prices.bill P L w m e l r f z k p := by
  simp only [bill,Prices.bill,D.level_eq]
  split
  · rw [D.localValue_eq]
    apply Prices.local_congr
    intro i a ha
    rw [D.test_eq,precision_eq]
  · exact Rat.cast_zero


end IntervalSums.Enumerate.PriceData
