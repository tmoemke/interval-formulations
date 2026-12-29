/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compressing scales and rounding contributions

We normalize by the smallest scale, cap ratios of consecutive scales by
`R`, and round in units of `1/R`. The construction proceeds from the
largest scale down. When adding a new smallest scale `s` below `t`,
multiply all old values by `min R (t/s)` and raise each contribution to
at least `min 1 (x/s)`. This is the scale reduction in the appendix
expressed as an induction over the distinct scales.

All bounds hold simultaneously for every choice of letters. In particular
the height bound does not depend on the ratio of the original scales.
-/

namespace IntervalSums.Scale

open Finset
noncomputable section

/-- At the least scale `s`, the compressed answer is exact. -/
structure Compression (R : ℝ) (S : Finset ℝ) (s : ℝ) (f : ℝ → ℝ) : Prop where
  lower : ∀ x, 0 ≤ x → min 1 (x/s) ≤ f x
  upper : ∀ x, 0 ≤ x → f x ≤ x/s
  size : ∀ x, 0 ≤ x → f x ≤ R ^ (S.card - 1)
  error : ∀ y ∈ S, ∀ x, 0 ≤ x → |clip (x/y) - clip (f x / f y)| ≤ 1 / R

variable {R s t : ℝ} {S : Finset ℝ} {g : ℝ → ℝ}

theorem Compression.nonneg (h : Compression R S t g) (ht : 0 < t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x :=
  (le_min zero_le_one (div_nonneg hx ht.le)).trans (h.lower x hx)

theorem Compression.one_le (h : Compression R S t g) (ht : 0 < t)
    {y : ℝ} (hy : t ≤ y) : 1 ≤ g y :=
  (le_min le_rfl ((one_le_div ht).mpr hy)).trans (h.lower y (ht.le.trans hy))

private theorem first_error (hR : 1 ≤ R) (hs : 0 < s) {f : ℝ → ℝ}
    (lo : ∀ x, 0 ≤ x → min 1 (x/s) ≤ f x)
    (hi : ∀ x, 0 ≤ x → f x ≤ x/s) (x : ℝ) (hx : 0 ≤ x) :
    |clip (x/s) - clip (f x / f s)| ≤ 1 / R := by
  have fs : f s = 1 := by
    have hlo := lo s hs.le
    have hhi := hi s hs.le
    rw [div_self hs.ne', min_self] at hlo
    rw [div_self hs.ne'] at hhi
    exact le_antisymm hhi hlo
  rw [fs, div_one]
  have e : clip (x/s) = clip (f x) := by
    rcases le_total (x/s) 1 with h | h
    · have h' := lo x hx
      rw [min_eq_right h] at h'
      rw [le_antisymm h' (hi x hx)]
    · rw [clip_eq_one h, clip_eq_one ((le_min le_rfl h).trans (lo x hx))]
  rw [e, sub_self, abs_zero]
  exact div_nonneg zero_le_one (zero_le_one.trans hR)

private theorem small_error (hR : 1 ≤ R) {x y : ℝ} (hx : x ≤ 1 / R)
    (hy : y ≤ 1 / R) : |clip x - clip y| ≤ 1 / R := by
  have hp := div_nonneg zero_le_one (zero_le_one.trans hR)
  have bound {z : ℝ} (hz : z ≤ 1 / R) : clip z ≤ 1 / R :=
    (min_le_right _ _).trans (max_le hp hz)
  rw [abs_le]
  constructor <;> linarith [(clip_mem x).1, (clip_mem y).1, bound hx, bound hy]

private def extend (s t R : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  max (min 1 (x/s)) (min R (t/s) * g x)

private theorem extend_error (hR : 1 ≤ R) (hs : 0 < s) (hst : s ≤ t)
    (hg : Compression R S t g) (y : ℝ) (hy : y ∈ S) (hty : t ≤ y)
    (x : ℝ) (hx : 0 ≤ x) :
    |clip (x/y) - clip (extend s t R g x / extend s t R g y)| ≤ 1 / R := by
  let c := min R (t/s)
  have ht := hs.trans_le hst
  have hc : 1 ≤ c := le_min hR ((one_le_div hs).mpr hst)
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hgy := hg.one_le ht hty
  have ec : extend s t R g y = c * g y :=
    max_eq_right ((min_le_left ..).trans (one_le_mul_of_one_le_of_one_le hc hgy))
  rw [ec]
  rcases le_or_gt (min 1 (x/s)) (c * g x) with h | h
  · have ex : extend s t R g x = c * g x := max_eq_right h
    rw [ex, mul_div_mul_left _ _ hcp.ne']
    exact hg.error y hy x hx
  have hsmall : c * g x < 1 := h.trans_le (min_le_left ..)
  have hgx : g x < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (hg.nonneg ht hx) hc) hsmall
  have hxt : x/t ≤ g x := (min_le_iff.mp (hg.lower x hx)).resolve_left (not_le_of_gt hgx)
  have ecR : c = R := by
    rcases le_total R (t/s) with hrt | hrt
    · exact min_eq_left hrt
    exfalso
    apply (not_le_of_gt h)
    calc
      _ ≤ x/s := min_le_right ..
      _ = c * (x/t) := by rw [show c = t/s from min_eq_right hrt]; field_simp
      _ ≤ c * g x := mul_le_mul_of_nonneg_left hxt hcp.le
  apply small_error hR
  · have hcg : g x ≤ 1 / c := (le_div_iff₀ hcp).mpr (by rw [mul_comm]; exact hsmall.le)
    exact (div_le_div_of_nonneg_left hx ht hty).trans
      (hxt.trans (by simpa only [ecR] using hcg))
  · have ex : extend s t R g x ≤ 1 := max_le (min_le_left ..) hsmall.le
    have hcy : c ≤ c * g y := le_mul_of_one_le_right hcp.le hgy
    exact div_le_div₀ zero_le_one ex (zero_lt_one.trans_le hR) (ecR.ge.trans hcy)

private theorem extend_compression (hR : 1 ≤ R) (hs : 0 < s) (ne : S.Nonempty)
    (hmin : ∀ y ∈ S, s < y) (hg : Compression R S (S.min' ne) g) :
    Compression R (insert s S) s (extend s (S.min' ne) R g) := by
  let t := S.min' ne
  have hst : s ≤ t := (hmin _ (S.min'_mem ne)).le
  have ht := hs.trans_le hst
  have hc : 0 ≤ min R (t/s) := le_min (zero_le_one.trans hR) (by positivity)
  have hlo : ∀ x, 0 ≤ x → min 1 (x/s) ≤ extend s t R g x :=
    fun x _ => le_max_left ..
  have hhi : ∀ x, 0 ≤ x → extend s t R g x ≤ x/s := by
    intro x hx
    apply max_le (min_le_right ..)
    calc
      _ ≤ t/s * (x/t) := mul_le_mul (min_le_right ..) (hg.upper x hx) (hg.nonneg ht hx)
        (by positivity)
      _ = x/s := by field_simp
  refine ⟨hlo, hhi, ?_, ?_⟩
  · intro x hx
    apply max_le ((min_le_left ..).trans (one_le_pow₀ hR))
    have hnot : s ∉ S := fun h => (lt_irrefl s) (hmin s h)
    have hcard := card_pos.mpr ne
    calc
      _ ≤ R * R ^ (S.card - 1) := mul_le_mul (min_le_left ..) (hg.size x hx)
        (hg.nonneg ht hx) (zero_le_one.trans hR)
      _ = _ := by
        rw [card_insert_of_notMem hnot, ← pow_succ', Nat.sub_add_cancel hcard]
        rfl
  · intro y hy x hx
    rcases mem_insert.mp hy with rfl | hy
    · exact first_error hR hs hlo hhi x hx
    · exact extend_error hR hs hst hg y hy (S.min'_le _ hy) x hx

theorem Compression.singleton (hR : 1 ≤ R) (hs : 0 < s) :
    Compression R {s} s (fun x => min 1 (x/s)) := by
  let f (x : ℝ) := min 1 (x/s)
  have lo : ∀ x, 0 ≤ x → min 1 (x/s) ≤ f x := fun _ _ => le_rfl
  have hi : ∀ x, 0 ≤ x → f x ≤ x/s := fun _ _ => min_le_right ..
  refine ⟨lo,hi,fun _ _ => (min_le_left ..).trans (one_le_pow₀ hR),?_⟩
  intro y hy
  rw [mem_singleton.mp hy]
  exact first_error hR hs lo hi

theorem Compression.prepend (hR : 1 ≤ R) (hs : 0 < s) (ne : S.Nonempty)
    (hmin : ∀ y ∈ S, s < y) (hg : Compression R S (S.min' ne) g) :
    Compression R (insert s S) s
      (fun x => max (min 1 (x/s)) (min R (S.min' ne / s) * g x)) :=
  extend_compression hR hs ne hmin hg

/-- Compress every nonempty finite family of positive real scales at once. -/
theorem exists_compression (hR : 1 ≤ R) (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y) :
    ∃ f, Compression R S (S.min' ne) f := by
  induction S using Finset.induction_on_min with
  | empty => exact (not_nonempty_empty ne).elim
  | insert s S hmin ih =>
    have hs := pos s (mem_insert_self ..)
    have eq : (insert s S).min' ne = s := by
      apply (min'_eq_iff ..).mpr
      refine ⟨mem_insert_self .., fun b hb => ?_⟩
      rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact (hmin b hb).le
    rw [eq]
    by_cases hn : S.Nonempty
    · obtain ⟨g, hg⟩ := ih hn (fun y hy => pos y (mem_insert_of_mem hy))
      exact ⟨_, extend_compression hR hs hn hmin hg⟩
    · rw [not_nonempty_iff_eq_empty.mp hn, insert_empty_eq]
      exact ⟨_,Compression.singleton hR hs⟩

/-- `units R f x` uses nonnegative integers even when the input is real. -/
def units (R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℕ := ⌊R * f x⌋₊

/-- Rounding after compression costs at most one more unit of `1/R`
in the normalized contribution of any one letter. -/
theorem letter_error (hR : 1 ≤ R) (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y)
    (hg : Compression R S (S.min' ne) g) {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ S) :
    |clip (x/y) - clip (units R g x / (R * g y))| ≤ 2 / R := by
  have ht := pos _ (S.min'_mem ne)
  have hRp := zero_lt_one.trans_le hR
  have hx' := hg.nonneg ht hx
  have hy' := hg.one_le ht (S.min'_le y hy)
  have hpos := hRp.trans_le (le_mul_of_one_le_right hRp.le hy')
  apply (abs_sub_le _ (clip (g x/g y)) _).trans
  rw [show (2 : ℝ) / R = 1 / R + 1 / R by ring]
  apply add_le_add (hg.error y hy x hx)
  rw [← mul_div_mul_left (g x) _ hRp.ne']
  apply (clip_dist ..).trans
  rw [units, ← sub_div, abs_div, abs_of_pos hpos,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hRp.le hx')))]
  exact div_le_div₀ zero_le_one (by linarith [Nat.lt_floor_add_one (R * g x)])
    hRp (le_mul_of_one_le_right hRp.le hy')

/-- Nonnegative summands may be individually clipped before addition. -/
theorem clip_sum {α : Type*} (T : Finset α) (x : α → ℝ) (hx : ∀ i ∈ T, 0 ≤ x i) :
    clip (∑ i ∈ T, x i) = clip (∑ i ∈ T, clip (x i)) := by
  by_cases hall : ∀ i ∈ T, x i ≤ 1
  · congr 1
    exact sum_congr rfl fun i hi => by
      rw [clip, max_eq_right (hx i hi), min_eq_right (hall i hi)]
  · push Not at hall
    obtain ⟨i, hi, hbig⟩ := hall
    have hu := single_le_sum hx hi
    have hv : clip (x i) ≤ ∑ j ∈ T, clip (x j) :=
      single_le_sum (fun j _ => (clip_mem (x j)).1) hi
    rw [clip_eq_one hbig.le] at hv
    rw [clip_eq_one (hbig.le.trans hu), clip_eq_one hv]

private theorem clip_div_sum {α : Type*} (T : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i) {y : ℝ} (hy : 0 < y) :
    clip ((∑ i ∈ T, x i) / y) = clip (∑ i ∈ T, clip (x i / y)) := by
  rw [div_eq_mul_inv, sum_mul]
  simp_rw [← div_eq_mul_inv]
  exact clip_sum T _ (fun i hi => div_nonneg (hx i hi) hy.le)

/-- The same compressed data work for every subset of positions,
in particular for both sides of any cut. -/
theorem sum_error {n : ℕ} (hR : 1 ≤ R) (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y)
    (hg : Compression R S (S.min' ne) g) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    {y : ℝ} (hy : y ∈ S) (T : Finset (Fin n)) :
    |clip ((∑ i ∈ T, x i) / y) - clip (↑(∑ i ∈ T, units R g (x i)) / (R * g y))| ≤
      n * (2 / R) := by
  have hRp := zero_lt_one.trans_le hR
  have hgy := hg.one_le (pos _ (S.min'_mem ne)) (S.min'_le y hy)
  have hp := hRp.trans_le (le_mul_of_one_le_right hRp.le hgy)
  rw [Nat.cast_sum, clip_div_sum T x (fun i _ => hx i) (pos y hy),
    clip_div_sum T _ (fun _ _ => Nat.cast_nonneg _) hp]
  apply (clip_dist ..).trans
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul T _ (2 / R) (fun i _ => letter_error hR ne pos hg (hx i) hy)).trans
  rw [nsmul_eq_mul]
  have hcard : T.card ≤ n := by simpa using card_le_univ T
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- An explicit height that depends on the number, but not the spread,
of the input scales. -/
def height (n m : ℕ) (R : ℝ) : ℕ := Nat.clog 2 n + m * Nat.clog 2 ⌈R⌉₊

private theorem height_bound (n m : ℕ) (hR : 1 ≤ R) :
    n * R ^ m ≤ (2 : ℝ) ^ height n m R := by
  have hn : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hc : R ≤ (2 : ℝ) ^ Nat.clog 2 ⌈R⌉₊ := (Nat.le_ceil R).trans
    (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈R⌉₊)
  rw [height, pow_add, Nat.mul_comm m, pow_mul]
  have hR' := zero_le_one.trans hR
  exact mul_le_mul hn (pow_le_pow_left₀ hR' hc m) (by positivity) (by positivity)

private theorem compressed_bound (hR : 1 ≤ R) (ne : S.Nonempty)
    (hg : Compression R S (S.min' ne) g) {x : ℝ} (hx : 0 ≤ x) :
    R * g x ≤ R ^ S.card := by
  apply (mul_le_mul_of_nonneg_left (hg.size x hx) (zero_le_one.trans hR)).trans
  rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr ne)]

/-- A single change of units, uniform over the chosen word, the
positive scales in `S` and every subset of up to `n` positions. -/
structure Reduction (n : ℕ) (S : Finset ℝ) (ε : ℝ) where
  H : ℕ
  unit : ℝ → ℕ
  scale : ℝ → ℝ
  short : H ≤ height n S.card (8 * n / ε)
  inRange : ∀ y ∈ S, 1 ≤ scale y ∧ scale y ≤ (2 : ℝ) ^ H
  fits : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, unit (x i)) ≤ 2 ^ H
  error : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ y ∈ S, ∀ T : Finset (Fin n),
    |clip ((∑ i ∈ T, x i) / y) - clip (↑(∑ i ∈ T, unit (x i)) / scale y)| ≤ ε / 4

/-- Build the reduction using a specified compression function. -/
def Reduction.ofCompression {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y)
    (hg : Compression (8 * n / ε) S (S.min' ne) g) : Reduction n S ε := by
  let R : ℝ := 8 * n / ε
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := (one_le_div he).mpr (by linarith)
  have hRp := zero_lt_one.trans_le hR
  have ht := pos _ (S.min'_mem ne)
  have bound := height_bound n S.card hR
  refine ⟨height n S.card R, units R g, fun y => R * g y, le_rfl, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨one_le_mul_of_one_le_of_one_le hR (hg.one_le ht (S.min'_le _ hy)), ?_⟩
    exact (compressed_bound hR ne hg (pos y hy).le).trans
      ((le_mul_of_one_le_left (by positivity) hn').trans bound)
  · intro x hx
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    apply le_trans _ bound
    have hu : ∀ i ∈ univ, (units R g (x i) : ℝ) ≤ R ^ S.card := fun i _ =>
      (Nat.floor_le (mul_nonneg hRp.le (hg.nonneg ht (hx i)))).trans
        (compressed_bound hR ne hg (hx i))
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ _ hu
  · intro x hx y hy T
    apply (sum_error hR ne pos hg x hx hy T).trans_eq
    have hn0 : (0 : ℝ) < n := by positivity
    unfold R
    field_simp
    ring

/-- The first two errors in the appendix together cost at most `ε/4`. -/
theorem exists_reduction {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ne : S.Nonempty) (pos : ∀ y ∈ S, 0 < y) : Nonempty (Reduction n S ε) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ 8 * (n:ℝ) / ε := (one_le_div he).mpr (by linarith)
  obtain ⟨g, hg⟩ := exists_compression hR ne pos
  exact ⟨Reduction.ofCompression hn he he' ne pos hg⟩

end
end IntervalSums.Scale

