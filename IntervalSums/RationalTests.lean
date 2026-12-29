/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalFee

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deciding local correction tests and evaluating a rational rank

The pattern and both endpoint tests are checked before the interior
marks are counted. The decisions use only natural numbers and the
Boolean outcomes of the supplied comparison function.
-/
namespace IntervalSums.Enumerate.PriceData
open Finset Geometry

variable {n H : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

private instance (k a j b : ℕ) : Decidable (PatternIndex.Valid k a j b) :=
  decidable_of_iff (a ≤ j ∧ j ≤ b ∧ j ≤ a+1 ∧ b ≤ j+1 ∧ Shift.Joined a j b k ∧
    (k = 0 ∨ ¬ Shift.Joined a j b (k-1)))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
     fun h => ⟨h.left,h.right,h.nearLeft,h.nearRight,h.joined,h.first⟩⟩

private instance (k u : ℕ) (p : Fin 96) (z : Label) : Decidable (Allowed k u p z) :=
  decidable_of_iff (PatternIndex.Valid k z.a z.j z.b ∧ z.parent k = u ∧ z.key k = p ∧
    (z.part = .right → z.a = z.j) ∧ (z.part = .left → z.b = z.j))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
     fun h => ⟨h.valid,h.anc,h.key,h.repeatLeft,h.repeatRight⟩⟩

private instance (a : Part) (i : Fin 3) : Decidable (Uses a i) := by
  cases a <;> unfold Uses <;> infer_instance

abbrev Tests := Fin 3 → ℕ → Bool

def passes (l r k q : ℕ) (p : Fin 96) (z : Z) (t : Tests) : Bool :=
  let u := get k 0 p
  decide (Allowed k 0 p u ∧
    (∀ i, Uses u.part i → l ≤ D.cuts i z ∧ D.cuts i z ≤ r) ∧
    ∀ i, Uses u.part i → t i 0 = true ∧ ¬ t i q = true)

theorem passes_eq (l r k q : ℕ) (p : Fin 96) (z : Z) (t : Tests) :
    D.passes l r k q p z t = true ↔
      Geometry.passes P l r k q p z (fun i a => t i a) := by
  simp only [passes,decide_eq_true_eq,D.cuts_eq,Geometry.passes,Geometry.inRange]

def estimate (h k q : ℕ) (p : Fin 96) (t : Tests) (i : Fin 3) : ℚ :=
  (pick k 0 p i : ℚ) * 2^h + (2:ℚ)^h / q *
    ∑ a ∈ range (q-1), if t i (a+1) then 1 else 0

theorem estimate_eq (h k q : ℕ) (p : Fin 96) (t : Tests) (i : Fin 3) :
    (estimate h k q p t i : ℝ) = Geometry.estimate h k q p (fun j a => t j a) i := by
  simp only [estimate,Geometry.estimate,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_sum,apply_ite Rat.cast,
    Rat.cast_one,Rat.cast_zero]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : t i (a+1) = true <;> simp only [ha, if_true]

def answer (s a b : ℚ) : ℚ := min 1 (max 0 ((b-a)/s))

theorem answer_mem (s a b : ℚ) : answer s a b ∈ Set.Icc (0:ℚ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem answer_eq (s a b : ℚ) :
    (answer s a b : ℝ) = IntervalSums.answer s a b := by
  simp [answer,IntervalSums.answer,clip]


end IntervalSums.Enumerate.PriceData
