/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Comparison
public import IntervalSums.AnchorSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Searching the bins of a pivot

A bin boundary is indexed by the bin on its right. Ties belong to
that bin. The search result always lies in the prescribed inclusive
range, including for inconsistent replies. A correct search clips
the true bin to that range.
-/

namespace IntervalSums.Comparison
open Finset

variable {d m U : ℕ}

structure Bins (d m : ℕ) where
  cut : ℕ → Number d
  mono : Monotone cut

namespace Bins

variable (B : Bins d m)

/-- There are m possible boundaries for bins 0 through m. -/
def bin (y : Number d) := ((range m).filter fun j => B.cut (j+1) ≤ y).card

theorem bin_le (y : Number d) : B.bin y ≤ m :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem bin_mono : Monotone B.bin := by
  intro x y h
  exact card_le_card (fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩)

theorem bin_lt (y : Number d) {b : ℕ} (hb : 0 < b) (hu : b ≤ m) :
    B.bin y < b ↔ y < B.cut b := by
  constructor
  · intro h
    by_contra! h'
    have hsub : range b ⊆ (range m).filter (fun j => B.cut (j+1) ≤ y) := by
      intro i hi
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_le hu),(B.mono hi').trans h'⟩
    exact h.not_ge ((card_range b).symm.le.trans (card_le_card hsub))
  intro h
  have hsub : (range m).filter (fun j => B.cut (j+1) ≤ y) ⊆ range (b-1) := by
    intro i hi
    apply mem_range.mpr
    have hl := (mem_filter.mp hi).2
    have he : ¬ b ≤ i+1 := fun hh => h.not_ge ((B.mono hh).trans hl)
    omega
  exact ((card_le_card hsub).trans (card_range _).le).trans_lt (by omega)

def thresholds := (range m).image fun j => B.cut (j+1)

theorem thresholds_le : B.thresholds.card ≤ m := card_image_le.trans (card_range _).le

theorem threshold_mem {b : ℕ} (hb : 0 < b) (hu : b ≤ m) : B.cut b ∈ B.thresholds :=
  mem_image.mpr ⟨b-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hb]⟩

def bad (hU : 0 < U) (y : Number d) := B.thresholds.biUnion (mistakes hU y)

theorem bad_card (hU : 0 < U) (hd : d+10 ≤ U) (y : Number d) :
    (B.bad hU y).card * U^32 ≤ m * Fintype.card (Seed U hU) :=
  (union_bound hU hd y _).trans (Nat.mul_le_mul_right _ B.thresholds_le)

theorem good {hU : 0 < U} {t : Seed U hU} {y : Number d} (ht : t ∉ B.bad hU y)
    {b : ℕ} (hb : 0 < b) (hu : b ≤ m) :
    less t (B.cut b) (truthful t y) = decide (B.bin y < b) := by
  have he : less t (B.cut b) (truthful t y) = decide (y < B.cut b) := by
    by_contra h
    exact ht (mem_biUnion.mpr ⟨_,B.threshold_mem hb hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  simp only [he,B.bin_lt y hb hu]

end Bins

/-- All occupied bins of a monotone rule are realized by threshold
comparisons. The cut at the bin index is its smallest representative.
Unoccupied indices use the next available index. -/
theorem realize (g : Number d → ℕ) (hg : Monotone g)
    (hu : ∀ y, g y ≤ m) :
    ∃ (k : ℕ) (B : Bins d k), k ≤ m ∧ B.bin = g ∧
      ∀ y, g (B.cut (g y)) = g y := by
  let yMax : Number d := ⟨2^d-1,by have := Nat.two_pow_pos d; omega⟩
  let k := g yMax
  have hk (y : Number d) : g y ≤ k := hg (show y ≤ yMax from
    Nat.le_sub_one_of_lt y.isLt)
  let S (i : ℕ) := univ.filter (fun y => min k i ≤ g y)
  have hn (i) : (S i).Nonempty :=
    ⟨yMax,mem_filter.mpr ⟨mem_univ _,min_le_left ..⟩⟩
  let c (i) := (S i).min' (hn i)
  have hc (i) : min k i ≤ g (c i) := (mem_filter.mp (min'_mem _ (hn i))).2
  have iffCut (i) (y) : c i ≤ y ↔ min k i ≤ g y :=
    ⟨fun h => (hc i).trans (hg h),fun h => min'_le (S i) y (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let B : Bins d k := ⟨c,fun i j h => (iffCut i (c j)).mpr ((min_le_min le_rfl h).trans (hc j))⟩
  refine ⟨k,B,hu _,?_,?_⟩
  · funext y
    have eq (b) (hb : 0 < b) (hu' : b ≤ k) : B.bin y < b ↔ g y < b := by
      rw [B.bin_lt y hb hu',lt_iff_not_ge]
      exact Iff.trans (not_congr (iffCut b y)) (by rw [min_eq_right hu',not_le])
    rcases lt_trichotomy (B.bin y) (g y) with hl|he|hl
    · exact ((eq _ (by omega) (hk y)).mp hl).false.elim
    · exact he
    exact ((eq _ (by omega) (B.bin_le y)).mpr hl).false.elim
  intro y
  apply le_antisymm (hg ((iffCut (g y) y).mpr (min_le_right ..)))
  simpa only [min_eq_right (hk y)] using hc (g y)

/-- Convert the index of the first bin on the right to the index
of the last bin on the left in the common pivot search. -/
def locate (f : ℕ → Bool) (l r : ℕ) :=
  Anchor.Search.findBin (fun j => f (j+1)) (Nat.clog 2 (r-l+1)) l r

theorem locate_range (f : ℕ → Bool) {l r : ℕ} (hl : l ≤ r) :
    l ≤ locate f l r ∧ locate f l r ≤ r := Anchor.Search.in_range _ _ hl

theorem locate_correct {f : ℕ → Bool} {v l r : ℕ} (hl : l ≤ r) (hr : r ≤ m)
    (hf : ∀ b, 0 < b → b ≤ m → f b = decide (v < b)) :
    locate f l r = max l (min r v) := by
  refine Anchor.Search.truthful _ ?_ (by omega) (Nat.le_pow_clog (by decide) _)
  intro j hj hj'
  rw [hf _ (by omega) (by omega),decide_eq_true_eq]
  omega

end IntervalSums.Comparison
