/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Scale
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Floor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the scale reduction on rational data

Sorting is performed once. A right-to-left pass then evaluates each
contribution and each scale using the capped ratio of consecutive
scales. The same list defines a reduction on all nonnegative reals.
-/
namespace IntervalSums.Scale.Rational
open Finset

def compress {K : Type} [Zero K] [One K] [Div K] [Mul K] [Min K] [Max K]
    (R x : K) : List K → K
  | [] => 0
  | [s] => min 1 (x / s)
  | s :: t :: xs => max (min 1 (x / s)) (min R (t / s) * compress R x (t :: xs))

def ordered (ys : List ℚ) : List ℚ := ys.toFinset.sort

noncomputable def realList (ys : List ℚ) := ys.map (fun x : ℚ => (x : ℝ))

theorem compress_cast (R x : ℚ) (ys : List ℚ) :
    ((compress R x ys : ℚ) : ℝ) = compress (R : ℝ) (x : ℝ) (realList ys) := by
  induction ys with
  | nil => simp [compress,realList]
  | cons s ys ih =>
    cases ys with
    | nil => simp [compress,realList]
    | cons t ys =>
      change ((max (min 1 (x / s)) (min R (t / s) * compress R x (t :: ys)) : ℚ) : ℝ) =
        max (min 1 ((x:ℝ) / s)) (min (R:ℝ) (t / (s:ℝ)) * compress (R:ℝ) x (realList (t :: ys)))
      push_cast
      rw [ih]

noncomputable section
open Classical

theorem compression {S : Finset ℝ} {R : ℝ} (hR : 1 ≤ R)
    (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y) :
    Compression R S (S.min' ne) (fun x => compress R x S.sort) := by
  induction S using Finset.induction_on_min with
  | empty => exact (not_nonempty_empty ne).elim
  | insert a S ha ih =>
    have h₀ : a ∉ S := fun h => (lt_irrefl a) (ha _ h)
    have hmin : (insert a S).min' ne = a := by
      apply (min'_eq_iff ..).mpr
      exact ⟨mem_insert_self ..,fun y hy => (mem_insert.mp hy).elim
        (fun e => e.ge) (fun h => (ha _ h).le)⟩
    rw [hmin,sort_insert (· ≤ ·) (fun y hy => (ha y hy).le) h₀]
    have hpos := pos _ (mem_insert_self ..)
    by_cases hn : S.Nonempty
    · have h := Compression.prepend hR hpos hn ha (ih hn
        (fun y hy => pos y (mem_insert_of_mem hy)))
      have ht := min'_eq_sorted_zero (h := hn)
      cases eq : S.sort with
      | nil =>
        have hmem := (mem_sort (· ≤ ·)).mpr (S.min'_mem hn)
        rw [eq] at hmem
        exact (List.not_mem_nil hmem).elim
      | cons t ys =>
        have he : S.min' hn = t := by simpa [eq] using ht
        rw [eq,he] at h
        exact h
    · rw [not_nonempty_iff_eq_empty.mp hn,insert_empty_eq,sort_empty]
      exact Compression.singleton hR hpos

end
end IntervalSums.Scale.Rational
