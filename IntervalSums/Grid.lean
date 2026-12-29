/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rounding marks in the weighted coordinate

Fix one query height. The three rows of `cuts` give the left endpoint,
distinguished cut and right endpoint of each score address. They may coincide.
The coordinate `coord n w cuts t` represents the manuscript's `T(t−1)`.
As in `Marks`, the mark just before cut zero is stored as zero.

For a fixed mark the rounded comparison can err only on cuts whose entire
increment lies inside one cell. The proof of `charge` counts all such addresses
with their full absolute weight, including any repeated occurrences.
-/

namespace IntervalSums.Grid

open Finset
noncomputable section

variable {D : Type*} [Fintype D] (n : ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ)

/-- Total absolute weight of the addresses at the current height. -/
def total : ℝ := ∑ d, |w d|

theorem total_nonneg : 0 ≤ total w := sum_nonneg fun _ _ => abs_nonneg _

/-- Count a given cut once for each occurrence below the boundary `t`. -/
def massBelow (cut : D → ℕ) (t : ℕ) : ℝ :=
  ∑ d, if cut d < t then |w d| else 0

theorem massBelow_mono (cut : D → ℕ) : Monotone (massBelow w cut) := by
  intro l r hlr
  apply sum_le_sum
  intro d _
  by_cases h : cut d < l
  · simp [h, lt_of_lt_of_le h hlr]
  · simp only [if_neg h]
    split <;> first | exact abs_nonneg _ | exact le_rfl

theorem massBelow_le (cut : D → ℕ) (t : ℕ) : massBelow w cut t ≤ total w := by
  apply sum_le_sum
  intro d _
  split <;> first | exact abs_nonneg _ | exact le_rfl

/-- One coordinate is used for all three occurrences of each address. -/
def coord (t : ℕ) : ℝ :=
  (t : ℝ) + n / total w * ∑ i, massBelow w (cuts i) t

@[simp] theorem coord_zero : coord n w cuts 0 = 0 := by
  simp [coord, massBelow]

theorem coord_strictMono : StrictMono (coord n w cuts) := by
  intro l r hlr
  have hn : 0 ≤ (n : ℝ) / total w := div_nonneg (Nat.cast_nonneg _) (total_nonneg w)
  exact add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hlr)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      massBelow_mono w (cuts i) hlr.le) hn)

theorem coord_nonneg (t : ℕ) : 0 ≤ coord n w cuts t := by
  rw [← coord_zero n w cuts]
  exact (coord_strictMono n w cuts).monotone (Nat.zero_le t)

theorem coord_end_le (hn : 0 < n) (hw : 0 < total w) :
    coord n w cuts (n+1) ≤ 5 * n := by
  have hmass : (∑ i, massBelow w (cuts i) (n+1)) ≤ 3 * total w := by
    calc
      _ ≤ ∑ _ : Fin 3, total w := sum_le_sum fun i _ => massBelow_le w (cuts i) _
      _ = 3 * total w := by simp
  have hscale : 0 ≤ (n : ℝ) / total w := by positivity
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ((n+1 : ℕ) : ℝ) + n / total w * (3 * total w) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmass hscale) _
    _ = (n : ℝ) + 1 + 3 * n := by
      rw [Nat.cast_succ, mul_left_comm, div_mul_cancel₀ _ hw.ne']
    _ ≤ 5 * n := by linarith

/-- Even one of the three rows earns the full weight increment at its cut. -/
theorem mass_increment_le (i : Fin 3) {l r : ℕ} (hlr : l ≤ r) :
    n / total w * (massBelow w (cuts i) r - massBelow w (cuts i) l) ≤
      coord n w cuts r - coord n w cuts l := by
  have hscale : 0 ≤ (n : ℝ) / total w := div_nonneg (Nat.cast_nonneg _) (total_nonneg w)
  have hmass :
      massBelow w (cuts i) r - massBelow w (cuts i) l ≤
      ∑ j, (massBelow w (cuts j) r - massBelow w (cuts j) l) :=
    single_le_sum (f := fun j => massBelow w (cuts j) r - massBelow w (cuts j) l)
      (fun j _ => sub_nonneg.mpr (massBelow_mono w (cuts j) hlr)) (mem_univ i)
  rw [sum_sub_distrib] at hmass
  have h := mul_le_mul_of_nonneg_left hmass hscale
  rw [mul_sub] at h
  have hlr' : (l : ℝ) ≤ r := Nat.cast_le.mpr hlr
  unfold coord
  linarith

/-- The error event compares truth values. The rounded test uses the left
boundary `u` of the cell containing the shifted mark `m`. -/
def changed (m : ℕ) (u : ℝ) (t : ℕ) : Prop :=
  ¬ (m ≤ t ↔ u ≤ coord n w cuts t)

instance (m : ℕ) (u : ℝ) (t : ℕ) : Decidable (changed n w cuts m u t) := by
  unfold changed
  infer_instance

variable {n w cuts} {m t : ℕ} {u Δ : ℝ}

theorem changed_iff (hu : u ≤ coord n w cuts m) :
    changed n w cuts m u t ↔ u ≤ coord n w cuts t ∧ t < m := by
  constructor
  · intro he
    have htm : t < m := by
      by_contra hf
      have h := le_of_not_gt hf
      exact he (iff_of_true h (hu.trans ((coord_strictMono n w cuts).monotone h)))
    refine ⟨?_, htm⟩
    by_contra hg
    exact he (iff_of_false (not_le_of_gt htm) hg)
  · rintro ⟨ht, htm⟩ eqv
    exact (not_le_of_gt htm) (eqv.mpr ht)

theorem changed_increment (hu : u ≤ coord n w cuts m) (hm : coord n w cuts m < u + Δ)
    (he : changed n w cuts m u t) :
    u ≤ coord n w cuts t ∧ coord n w cuts t < coord n w cuts (t+1) ∧
    coord n w cuts (t+1) ≤ coord n w cuts m ∧ coord n w cuts m < u + Δ := by
  obtain ⟨ht, htm⟩ := (changed_iff hu).mp he
  have mono := coord_strictMono n w cuts
  exact ⟨ht, mono (Nat.lt_succ_self _), mono.monotone htm, hm⟩

/-- The total absolute weight affected by a single test is at most `W Δ / n`.
No distinctness condition is needed on marks or cuts. -/
theorem charge (hn : 0 < n) (hw : 0 < total w) (i : Fin 3)
    (hu : u ≤ coord n w cuts m) (hm : coord n w cuts m < u + Δ) :
    (∑ d, if changed n w cuts m u (cuts i d) then |w d| else 0) ≤ total w * Δ / n := by
  have existsCut : ∃ t, u ≤ coord n w cuts t := ⟨m, hu⟩
  let l := Nat.find existsCut
  have hl : u ≤ coord n w cuts l := Nat.find_spec existsCut
  have hlm : l ≤ m := Nat.find_min' existsCut hu
  have hcount :
      (∑ d, if changed n w cuts m u (cuts i d) then |w d| else 0) ≤
        massBelow w (cuts i) m - massBelow w (cuts i) l := by
    unfold massBelow
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro d _
    by_cases h : changed n w cuts m u (cuts i d)
    · obtain ⟨ht, htm⟩ := (changed_iff hu).mp h
      have hlt : l ≤ cuts i d := Nat.find_min' existsCut ht
      simp [h, htm, not_lt.mpr hlt]
    · rw [if_neg h]
      by_cases hlt : cuts i d < l
      · simp [hlt, lt_of_lt_of_le hlt hlm]
      · rw [if_neg hlt, sub_zero]
        split <;> first | exact abs_nonneg _ | exact le_rfl
  have hn' : 0 < (n : ℝ) := by positivity
  have hbound := (mass_increment_le n w cuts i hlm).trans
    (show coord n w cuts m - coord n w cuts l ≤ Δ by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hw, mul_comm, mul_comm Δ] at hbound
  exact hcount.trans ((le_div_iff₀ hn').mpr hbound)

section Cells

/-- Least exponent of a dyadic length covering the given span. -/
private theorem dyadic_exists (span : ℝ) : ∃ k : ℕ, span ≤ (2 : ℝ)^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt span (show (1 : ℝ) < 2 by norm_num)
  exact ⟨k, hk.le⟩

def exponent (span : ℝ) : ℕ := Nat.find (dyadic_exists span)

def width (span : ℝ) : ℝ := 2 ^ exponent span

theorem width_pos (span : ℝ) : 0 < width span := by
  unfold width
  positivity

theorem span_le_width (span : ℝ) : span ≤ width span := Nat.find_spec (dyadic_exists span)

theorem width_le {span : ℝ} (h : 1 ≤ span) : width span ≤ 2 * span := by
  unfold width
  cases he : exponent span with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have hk : k < exponent span := by rw [he]; omega
    have hsmall : (2 : ℝ)^k < span := lt_of_not_ge (Nat.find_min (dyadic_exists span) hk)
    rw [pow_succ]
    linarith

/-- The grid origin is a multiple of the dyadic width. -/
def origin (g a : ℝ) : ℝ := (⌊a / g⌋₊ : ℝ) * g

/-- Index of the cell containing `v` in the grid starting at `o`. -/
def cell (o Δ v : ℝ) : ℕ := ⌊(v - o) / Δ⌋₊

def rounded (o Δ v : ℝ) : ℝ := o + (cell o Δ v : ℝ) * Δ

variable {a v g o : ℝ} {R : ℕ}

theorem origin_bounds (ha : 0 ≤ a) (hg : 0 < g) :
    origin g a ≤ a ∧ a < origin g a + g := by
  have hu := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one (a / g))
  rw [add_mul, one_mul] at hu
  exact ⟨(le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg ha hg.le)), hu⟩

theorem cell_mono (o : ℝ) (hΔ : 0 < Δ) : Monotone (cell o Δ) := by
  intro x y hxy
  exact Nat.floor_mono (div_le_div_of_nonneg_right ((sub_le_sub_iff_right o).mpr hxy) hΔ.le)

theorem cell_bounds (hv : o ≤ v) (hΔ : 0 < Δ) :
    rounded o Δ v ≤ v ∧ v < rounded o Δ v + Δ := by
  have hnon := div_nonneg (sub_nonneg.mpr hv) hΔ.le
  have hlo := (le_div_iff₀ hΔ).mp (Nat.floor_le hnon)
  have hhi := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one ((v - o) / Δ))
  rw [add_mul, one_mul] at hhi
  unfold rounded cell
  constructor <;> linarith

/-- The two width-`g` intervals suffice, even when the mark is exactly at
the last cut of a meeting with span `g`. -/
theorem cell_lt (ha : 0 ≤ a) (hav : a ≤ v) (hspan : v - a ≤ g) (hg : 0 < g) (hR : 0 < R) :
    cell (origin g a) (g / R) v < 2 * R := by
  obtain ⟨hl, hu⟩ := origin_bounds ha hg
  have hR' : 0 < (R : ℝ) := by positivity
  have hΔ := div_pos hg hR'
  have hv := sub_nonneg.mpr (hl.trans hav)
  apply (Nat.floor_lt (div_nonneg hv hΔ.le)).mpr
  rw [div_lt_iff₀ hΔ, Nat.cast_mul, Nat.cast_two, mul_assoc, mul_div_cancel₀ _ hR'.ne']
  linarith

/-- Re-expressing the origin relative to any descendant needs just one bit. -/
theorem relative_origin (ha : 0 ≤ a) (hav : a ≤ v) (hspan : v - a ≤ g) (hg : 0 < g) :
    ⌊v / g⌋₊ = ⌊a / g⌋₊ ∨ ⌊v / g⌋₊ = ⌊a / g⌋₊ + 1 := by
  have hl := Nat.floor_mono (div_le_div_of_nonneg_right hav hg.le)
  have hu : ⌊v / g⌋₊ < ⌊a / g⌋₊ + 2 := by
    apply (Nat.floor_lt (div_nonneg (ha.trans hav) hg.le)).mpr
    rw [div_lt_iff₀ hg, Nat.cast_add, Nat.cast_two, add_mul]
    have hb := (origin_bounds ha hg).2
    unfold origin at hb
    linarith
  omega

/-- The actual rounded mark satisfies the charge bound. -/
theorem cell_charge (hn : 0 < n) (hw : 0 < total w) (i : Fin 3)
    (ho : o ≤ coord n w cuts m) (hΔ : 0 < Δ) :
    (∑ d, if changed n w cuts m (rounded o Δ (coord n w cuts m)) (cuts i d)
      then |w d| else 0) ≤ total w * Δ / n := by
  obtain ⟨hl, hu⟩ := cell_bounds ho hΔ
  exact charge hn hw i hl hu

end Cells

section Meetings

/-- A nonempty meeting contains the increment of at least one cut. -/
theorem one_le_span {l r : ℕ} (hlr : l ≤ r) :
    1 ≤ coord n w cuts (r+1) - coord n w cuts l := by
  have hscale : 0 ≤ (n : ℝ) / total w := div_nonneg (Nat.cast_nonneg _) (total_nonneg w)
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ =>
      massBelow_mono w (cuts i) (Nat.le_succ_of_le hlr))) hscale
  have hlr' : (l : ℝ) ≤ r := Nat.cast_le.mpr hlr
  unfold coord
  rw [Nat.cast_succ]
  linarith

/-- Index range, cell containment and cost for a mark in a meeting `[l,r]`
using the manuscript's choice of grid. -/
theorem meeting_mark (hn : 0 < n) (hw : 0 < total w) {l r R : ℕ} (hR : 0 < R)
    (hlm : l ≤ m) (hmr : m ≤ r+1) (i : Fin 3) :
    let T := coord n w cuts
    let g := width (T (r+1) - T l)
    let o := origin g (T l)
    let δ := g / R
    let u := rounded o δ (T m)
    cell o δ (T m) < 2 * R ∧ u ≤ T m ∧ T m < u + δ ∧
      (∑ d, if changed n w cuts m u (cuts i d) then |w d| else 0) ≤ total w * δ / n := by
  intro T g o δ u
  have mono : Monotone T := (coord_strictMono n w cuts).monotone
  have hg : 0 < g := width_pos _
  have hδ : 0 < δ := div_pos hg (by positivity)
  have ht : 0 ≤ T l := coord_nonneg n w cuts _
  have ho : o ≤ T m := (origin_bounds ht hg).1.trans (mono hlm)
  have hspan : T m - T l ≤ g :=
    ((sub_le_sub_iff_right _).mpr (mono hmr)).trans (span_le_width _)
  obtain ⟨hl, hu⟩ := cell_bounds ho hδ
  exact ⟨cell_lt ht (mono hlm) hspan hg hR, hl, hu, charge hn hw i hl hu⟩

private theorem sum_segment (T : ℕ → ℝ) {l r : ℕ} (hlr : l ≤ r) :
    (∑ t ∈ range (r+1) \ range l, (T (t+1) - T t)) = T (r+1) - T l := by
  have h := sum_sdiff (f := fun t => T (t+1) - T t) (range_mono (Nat.le_succ_of_le hlr))
  rw [sum_range_sub, sum_range_sub] at h
  linarith

variable {M : Type*} (meetings : Finset M) (l r : M → ℕ)

/-- Physical intervals at one height and one distance are disjoint. They
therefore use disjoint increments of the common coordinate. -/
theorem sum_spans_le (hn : 0 < n) (hw : 0 < total w)
    (hvalid : ∀ i ∈ meetings, l i ≤ r i ∧ r i ≤ n)
    (hsep : ∀ i ∈ meetings, ∀ j ∈ meetings, i ≠ j → r i < l j ∨ r j < l i) :
    (∑ i ∈ meetings, (coord n w cuts (r i+1) - coord n w cuts (l i))) ≤ 5 * n := by
  let T := coord n w cuts
  let seg (i : M) := range (r i+1) \ range (l i)
  let inc (t : ℕ) := T (t+1) - T t
  have hdis : (↑meetings : Set M).PairwiseDisjoint seg := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro t hti htj
    simp only [seg, mem_sdiff, mem_range] at hti htj
    have := hsep i hi j hj hij
    omega
  have hsub : meetings.biUnion seg ⊆ range (n+1) := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_biUnion.mp ht
    exact range_mono (Nat.succ_le_succ (hvalid i hi).2) (mem_sdiff.mp hti).1
  calc
    _ = ∑ i ∈ meetings, ∑ t ∈ seg i, inc t := by
      exact sum_congr rfl fun i hi => (sum_segment T (hvalid i hi).1).symm
    _ = ∑ t ∈ meetings.biUnion seg, inc t := (sum_biUnion hdis).symm
    _ ≤ ∑ t ∈ range (n+1), inc t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ =>
        sub_nonneg.mpr ((coord_strictMono n w cuts) (Nat.lt_succ_self t)).le)
    _ = T (n+1) - T 0 := sum_range_sub T _
    _ ≤ 5 * n := by rw [show T 0 = 0 from coord_zero n w cuts, sub_zero]; exact coord_end_le _ _ _ hn hw

/-- This pays for all grids at fixed query height and meeting distance. -/
theorem sum_grid_le (hn : 0 < n) (hw : 0 < total w)
    (hvalid : ∀ i ∈ meetings, l i ≤ r i ∧ r i ≤ n)
    (hsep : ∀ i ∈ meetings, ∀ j ∈ meetings, i ≠ j → r i < l j ∨ r j < l i) :
    (∑ i ∈ meetings, width (coord n w cuts (r i+1) - coord n w cuts (l i))) ≤
      10 * n := by
  calc
    _ ≤ ∑ i ∈ meetings, 2 * (coord n w cuts (r i+1) - coord n w cuts (l i)) :=
      sum_le_sum fun i hi => width_le (one_le_span (hvalid i hi).1)
    _ ≤ 10 * n := by
      rw [← mul_sum]
      linarith [sum_spans_le (cuts := cuts) meetings l r hn hw hvalid hsep]

end Meetings

end
end IntervalSums.Grid
