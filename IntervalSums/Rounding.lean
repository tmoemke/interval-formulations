/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Grid
public import IntervalSums.Corrections
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing rounding errors for a fixed tree

There are at most `4² + 4² + 4³ = 96` slots for corrections and patterns at
one meeting. A slot uses at most three argument cuts. Extra slots and unused
arguments can be padded with arbitrary in-range marks, since every charge is
nonnegative.

This module sums the costs of actual grid-test reversals. In particular the
integer parameter `R` is the number of cells per dyadic length, whereas the
resolution `q` of a meeting specifies its `q+1` marks.
-/
namespace IntervalSums.Rounding

open Finset Grid
noncomputable section

variable {D : Type*} [Fintype D] {n R : ℕ} {w : D → ℝ} {cuts : Fin 3 → D → ℕ}

/-- Weighted sum for nonnegative errors. -/
def weighted (w f : D → ℝ) : ℝ := ∑ d, |w d| * f d

theorem weighted_add (w f g : D → ℝ) :
    weighted w (fun d => f d + g d) = weighted w f + weighted w g := by
  simp only [weighted, mul_add, sum_add_distrib]

theorem weighted_scale (w : D → ℝ) (c : ℝ) (f : D → ℝ) :
    weighted w (fun d => c * f d) = c * weighted w f := by
  unfold weighted
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_sum {I : Type*} (w : D → ℝ) (s : Finset I) (f : I → D → ℝ) :
    weighted w (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, weighted w (f i) := by
  simp only [weighted, mul_sum]
  exact sum_comm

/-- Each slot has a list of marks for each of the three arguments. -/
structure Meeting where
  lo : ℕ
  hi : ℕ
  q : ℕ
  mark : Fin 96 → Fin 3 → ℕ → ℕ

namespace Meeting

variable (B : Meeting)

/-- Only these geometric facts are needed for the test counts. -/
structure Valid (n : ℕ) : Prop where
  ordered : B.lo ≤ B.hi
  bounded : B.hi ≤ n
  positive : 0 < B.q
  inside : ∀ p i ν, ν ≤ B.q → B.lo ≤ B.mark p i ν ∧ B.mark p i ν ≤ B.hi+1

variable (n : ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ) (R : ℕ)

def g : ℝ := width (coord n w cuts (B.hi+1) - coord n w cuts B.lo)

def cellLeft (m : ℕ) : ℝ :=
  let T := coord n w cuts
  rounded (origin (B.g n w cuts) (T B.lo)) (B.g n w cuts / R) (T m)

def reversal (p : Fin 96) (i : Fin 3) (ν : ℕ) (d : D) : ℝ :=
  let m := B.mark p i ν
  if changed n w cuts m (B.cellLeft n w cuts R m) (cuts i d) then 1 else 0

/-- Both endpoint tests cost two each. There are `q-1` internal tests. -/
def rowCost (p : Fin 96) (i : Fin 3) (d : D) : ℝ :=
  let e := B.reversal n w cuts R p i
  2 * e 0 d + 2 * e B.q d + (6 / B.q) * ∑ ν ∈ range (B.q-1), e (ν+1) d

def cost (d : D) : ℝ := ∑ p, ∑ i, B.rowCost n w cuts R p i d

variable {n w cuts R}

theorem reversal_bound (hb : B.Valid n) (hn : 0 < n) (hw : 0 < total w)
    (hR : 0 < R) (p : Fin 96) (i : Fin 3) {ν : ℕ} (hν : ν ≤ B.q) :
    weighted w (B.reversal n w cuts R p i ν) ≤ total w * (B.g n w cuts / R) / n := by
  obtain ⟨hl, hr⟩ := hb.inside p i ν hν
  have he := (meeting_mark (cuts := cuts) hn hw hR hl hr i).2.2.2
  simp only [weighted, reversal, mul_ite, mul_one, mul_zero]
  exact he

theorem row_bound (hb : B.Valid n) (hn : 0 < n) (hw : 0 < total w)
    (hR : 0 < R) (p : Fin 96) (i : Fin 3) :
    weighted w (B.rowCost n w cuts R p i) ≤ 10 * (total w * (B.g n w cuts / R) / n) := by
  let L := total w * (B.g n w cuts / R) / n
  let e := B.reversal n w cuts R p i
  have hL : 0 ≤ L := by
    have hg : 0 < B.g n w cuts := width_pos _
    unfold L
    positivity
  have hq : 0 < (B.q : ℝ) := Nat.cast_pos.mpr hb.positive
  have he (ν : ℕ) (hν : ν ≤ B.q) : weighted w (e ν) ≤ L :=
    B.reversal_bound hb hn hw hR p i hν
  have hsum : weighted w (fun d => ∑ ν ∈ range (B.q-1), e (ν+1) d) ≤ B.q * L := by
    rw [weighted_sum w _ (fun ν => e (ν+1))]
    calc
      _ ≤ ∑ _ν ∈ range (B.q-1), L := by
        apply sum_le_sum
        intro ν hν
        have := mem_range.mp hν
        exact he _ (by omega)
      _ ≤ B.q * L := by
        rw [sum_const, nsmul_eq_mul, card_range]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hL
  have hscaled := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 6 / B.q by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hq.ne'] at hscaled
  change weighted w (fun d => 2 * e 0 d + 2 * e B.q d +
    (6 / B.q) * ∑ ν ∈ range (B.q-1), e (ν+1) d) ≤ 10 * L
  rw [weighted_add, weighted_add, weighted_scale, weighted_scale, weighted_scale]
  linarith [he 0 (Nat.zero_le _), he B.q le_rfl]

theorem meeting_bound (hb : B.Valid n) (hn : 0 < n) (hw : 0 < total w)
    (hR : 0 < R) :
    weighted w (B.cost n w cuts R) ≤
      (2880 * total w / (n * R)) * B.g n w cuts := by
  let L := 10 * (total w * (B.g n w cuts / R) / n)
  unfold cost
  rw [weighted_sum w _ (fun p d => ∑ i, B.rowCost n w cuts R p i d)]
  calc
    _ ≤ ∑ _p : Fin 96, ∑ _i : Fin 3, L := by
      apply sum_le_sum
      intro p _
      rw [weighted_sum w _ (B.rowCost n w cuts R p)]
      exact sum_le_sum fun i _ => B.row_bound hb hn hw hR p i
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, L]
      field_simp
      ring

end Meeting

/-- A collection of meetings for one height and one distance. -/
structure Slice (M : Type*) where
  active : Finset M
  data : M → Meeting

variable {M : Type*}

namespace Slice

variable (s : Slice M)

structure Valid (n : ℕ) : Prop where
  valid : ∀ i ∈ s.active, (s.data i).Valid n
  disjoint : ∀ i ∈ s.active, ∀ j ∈ s.active, i ≠ j →
    (s.data i).hi < (s.data j).lo ∨ (s.data j).hi < (s.data i).lo

def cost (n : ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ) (R : ℕ) (d : D) : ℝ :=
  ∑ i ∈ s.active, (s.data i).cost n w cuts R d

theorem slice_bound (hs : s.Valid n) (hn : 0 < n) (hR : 0 < R) :
    weighted w (s.cost n w cuts R) ≤ 28800 * total w / R := by
  rcases (total_nonneg w).eq_or_lt with hz | hw
  · have hzero (d : D) : |w d| = 0 := by
      have h : |w d| ≤ total w := single_le_sum (f := fun d => |w d|)
        (fun i _ => abs_nonneg _) (mem_univ d)
      exact le_antisymm (h.trans hz.ge) (abs_nonneg _)
    simp [weighted, hzero, ← hz]
  have hg : (∑ i ∈ s.active, (s.data i).g n w cuts) ≤ 10 * n :=
    sum_grid_le (cuts := cuts) s.active (fun i => (s.data i).lo) (fun i => (s.data i).hi)
      hn hw (fun i hi => ⟨(hs.valid i hi).ordered, (hs.valid i hi).bounded⟩) hs.disjoint
  unfold cost
  rw [weighted_sum w _ (fun i => (s.data i).cost n w cuts R)]
  calc
    _ ≤ ∑ i ∈ s.active, (2880 * total w / (n * R)) * (s.data i).g n w cuts :=
      sum_le_sum fun i hi => (s.data i).meeting_bound (hs.valid i hi) hn hw hR
    _ ≤ (2880 * total w / (n * R)) * (10 * n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by field_simp; ring

end Slice

/-- Rounding `q₀(k+1)²` up permits any positive real budget `q₀`. -/
def cells (q₀ : ℝ) (k : ℕ) : ℕ := ⌈q₀ * ((k : ℝ) + 1)^2⌉₊

theorem reciprocal_square_sum (K : ℕ) :
    (∑ k ∈ range K, (1 : ℝ) / (k + 1)^2) ≤ 2 := by
  have aux (t : ℕ) :
      (∑ k ∈ range (t+1), (1 : ℝ) / (k + 1)^2) + (1 : ℝ) / (t + 1) ≤ 2 := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have h : (1 : ℝ) / (t + 1 + 1)^2 + 1 / (t + 1 + 1) ≤ 1 / (t + 1) := by
        field_simp
        nlinarith
      linarith
  cases K with
  | zero => simp
  | succ t => have h : 0 ≤ (1 : ℝ) / (t + 1) := by positivity
              exact (le_add_of_nonneg_right h).trans (aux t)

variable {q₀ : ℝ}

theorem distance_bound (s : ℕ → Slice M) (K : ℕ) (hn : 0 < n) (hq : 0 < q₀)
    (hs : ∀ k < K, (s k).Valid n) :
    weighted w (fun d => ∑ k ∈ range K, (s k).cost n w cuts (cells q₀ k) d) ≤
      57600 / q₀ * total w := by
  have hw := total_nonneg w
  rw [weighted_sum w _ (fun k => (s k).cost n w cuts (cells q₀ k))]
  calc
    _ ≤ ∑ k ∈ range K, (28800 * total w / q₀) * (1 / (k + 1)^2) := by
      apply sum_le_sum
      intro k hk
      have hden : 0 < q₀ * ((k : ℝ) + 1)^2 := by positivity
      have hR : 0 < cells q₀ k := Nat.ceil_pos.mpr hden
      apply ((s k).slice_bound (hs k (mem_range.mp hk)) hn hR).trans
      calc
        _ ≤ 28800 * total w / (q₀ * ((k : ℝ) + 1)^2) :=
          div_le_div_of_nonneg_left (by positivity) hden (Nat.le_ceil _)
        _ = _ := by field_simp
    _ ≤ (28800 * total w / q₀) * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_sum K) (by positivity)
    _ = _ := by ring

/-- Restrict the address weights to one height, keeping the ambient domain. -/
def atHeight (w : D → ℝ) (height : D → ℕ) (h : ℕ) (d : D) : ℝ :=
  if height d = h then w d else 0

variable {H : ℕ} {height : D → ℕ}

theorem sum_by_height (w : D → ℝ) (f : ℕ → D → ℝ) (hb : ∀ d, height d < H) :
    weighted w (fun d => f (height d) d) =
      ∑ h ∈ range H, weighted (atHeight w height h) (f h) := by
  unfold weighted
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp [atHeight, apply_ite abs, ite_mul, mem_range, hb d]

theorem total_by_height (w : D → ℝ) (hb : ∀ d, height d < H) :
    (∑ h ∈ range H, total (atHeight w height h)) = total w := by
  simpa only [weighted, mul_one, total] using
    (sum_by_height w (fun _ _ => 1) hb).symm

/-- Fixed-tree accounting. The remaining pointwise premise says that the
change in an address is covered by the endpoint and internal tests reversed
by rounding. The conclusion sums over all distances and heights. -/
theorem fixed_round (s : ℕ → ℕ → Slice M) (K : ℕ) (hn : 0 < n) (hq : 0 < q₀)
    (hb : ∀ d, height d < H) (hs : ∀ h < H, ∀ k < K, (s h k).Valid n)
    (full approx : D → ℝ)
    (he : ∀ d, |full d - approx d| ≤
      ∑ k ∈ range K, (s (height d) k).cost n (atHeight w height (height d)) cuts
        (cells q₀ k) d) :
    (∑ d, |w d| * |full d - approx d|) ≤ 57600 / q₀ * (∑ d, |w d|) := by
  let f (h : ℕ) (d : D) :=
    ∑ k ∈ range K, (s h k).cost n (atHeight w height h) cuts (cells q₀ k) d
  calc
    _ ≤ weighted w (fun d => f (height d) d) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (he d) (abs_nonneg _)
    _ = ∑ h ∈ range H, weighted (atHeight w height h) (f h) := sum_by_height w f hb
    _ ≤ ∑ h ∈ range H, 57600 / q₀ * total (atHeight w height h) :=
      sum_le_sum fun h hh => distance_bound (s h) K hn hq (hs h (mem_range.mp hh))
    _ = _ := by rw [← mul_sum, total_by_height w hb]; rfl

/-- Data of a potential contribution to one address. The activation predicate
is independent of the mode of evaluation. It can exclude nonexistent patterns
or arguments outside the physical interval of the meeting. -/
structure Slot where
  active : Prop
  part : Part
  score : Score
  origin : Fin 3 → ℝ
  S : ℝ
  scale : ℝ
  block_pos : 0 < S
  scale_pos : 0 < scale
  scale_bound : S ≤ 2 * scale

/-- Left and right corrections need only two of the three membership tests. -/
def Slot.uses (z : Slot) (i : Fin 3) : Prop :=
  match z.part with
  | .left => i ≠ 2
  | .right => i ≠ 0
  | .joint => True

namespace Meeting

open Classical

variable (B : Meeting) (n : ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ)
  (R : ℕ) (p : Fin 96) (d : D)

/-- Mode `false` tests the actual mark, mode `true` its rounded left boundary. -/
def hit (b : Bool) (i : Fin 3) (ν : ℕ) : Prop :=
  let m := B.mark p i ν
  if b then B.cellLeft n w cuts R m ≤ coord n w cuts (cuts i d) else m ≤ cuts i d

def accept (z : Slot) (b : Bool) : Prop :=
  z.active ∧ ∀ i, z.uses i → B.hit n w cuts R p d b i 0 ∧ ¬ B.hit n w cuts R p d b i B.q

/-- The two endpoint marks test membership. Only internal marks determine
the rank offset. -/
def rank (z : Slot) (b : Bool) (i : Fin 3) : ℝ :=
  z.origin i + z.S / B.q *
    ∑ ν ∈ range (B.q-1), if B.hit n w cuts R p d b i (ν+1) then 1 else 0

def raw (z : Slot) (b : Bool) : ℝ :=
  let r := B.rank n w cuts R p d z b
  z.score.correction z.part (answer z.scale (r 0) (r 1)) (answer z.scale (r 1) (r 2))

def eval (z : Slot) (b : Bool) : ℝ :=
  if B.accept n w cuts R p d z b then B.raw n w cuts R p d z b else 0

def errors (i : Fin 3) : ℝ :=
  ∑ ν ∈ range (B.q-1), B.reversal n w cuts R p i (ν+1) d

theorem reversal_nonneg (i : Fin 3) (ν : ℕ) : 0 ≤ B.reversal n w cuts R p i ν d := by
  simp only [reversal]
  split <;> norm_num

theorem errors_nonneg (i : Fin 3) : 0 ≤ B.errors n w cuts R p d i :=
  sum_nonneg fun ν _ => B.reversal_nonneg n w cuts R p d i (ν+1)

theorem internal_le (i : Fin 3) :
    6 / B.q * B.errors n w cuts R p d i ≤ B.rowCost n w cuts R p i d := by
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (by norm_num) (B.reversal_nonneg n w cuts R p d i 0))
    (mul_nonneg (by norm_num) (B.reversal_nonneg n w cuts R p d i B.q)))

theorem row_nonneg (i : Fin 3) : 0 ≤ B.rowCost n w cuts R p i d :=
  (mul_nonneg (by positivity) (B.errors_nonneg n w cuts R p d i)).trans
    (B.internal_le n w cuts R p d i)

theorem reversal_eq (i : Fin 3) (ν : ℕ) :
    B.reversal n w cuts R p i ν d =
      |(if B.hit n w cuts R p d false i ν then (1 : ℝ) else 0) -
       (if B.hit n w cuts R p d true i ν then 1 else 0)| := by
  let m := B.mark p i ν
  by_cases a : m ≤ cuts i d <;>
    by_cases b : B.cellLeft n w cuts R m ≤ coord n w cuts (cuts i d) <;>
      simp [hit, reversal, changed, show B.mark p i ν = m from rfl, a, b]

theorem rank_diff (z : Slot) (i : Fin 3) :
    |B.rank n w cuts R p d z false i - B.rank n w cuts R p d z true i| ≤
      z.S / B.q * B.errors n w cuts R p d i := by
  have hscale : 0 ≤ z.S / B.q := div_nonneg z.block_pos.le (Nat.cast_nonneg _)
  unfold rank
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hscale, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hscale
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun ν _ => (B.reversal_eq n w cuts R p d i (ν+1)).symm.le

theorem answer_diff (z : Slot) {i j : Fin 3} (hij : i ≠ j) :
    let r := B.rank n w cuts R p d z
    |answer z.scale (r false i) (r false j) - answer z.scale (r true i) (r true j)| ≤
      2 / B.q * ∑ a, B.errors n w cuts R p d a := by
  intro r
  let E := B.errors n w cuts R p d
  have he : E j + E i ≤ ∑ a, E a := by
    rw [← sum_pair (f := E) hij.symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => B.errors_nonneg n w cuts R p d a)
  have he' : 0 ≤ ∑ a, E a := sum_nonneg fun a _ => B.errors_nonneg n w cuts R p d a
  apply (clip_dist _ _).trans
  rw [← sub_div, abs_div, abs_of_pos z.scale_pos, div_le_iff₀ z.scale_pos]
  calc
    _ = |(r false j - r true j) - (r false i - r true i)| := by ring_nf
    _ ≤ |r false j - r true j| + |r false i - r true i| := abs_sub _ _
    _ ≤ z.S / B.q * E j + z.S / B.q * E i :=
      add_le_add (B.rank_diff n w cuts R p d z j) (B.rank_diff n w cuts R p d z i)
    _ ≤ (2 * z.scale) / B.q * ∑ a, E a := by
      rw [← mul_add]
      exact mul_le_mul (div_le_div_of_nonneg_right z.scale_bound (Nat.cast_nonneg _))
        he (add_nonneg (B.errors_nonneg _ _ _ _ _ _ _) (B.errors_nonneg _ _ _ _ _ _ _))
        (div_nonneg (mul_nonneg (by norm_num) z.scale_pos.le) (Nat.cast_nonneg _))
    _ = _ := by unfold E; ring

theorem raw_diff (z : Slot) :
    |B.raw n w cuts R p d z false - B.raw n w cuts R p d z true| ≤
      ∑ i, B.rowCost n w cuts R p i d := by
  have h₁ := B.answer_diff n w cuts R p d z (i := 0) (j := 1) (by decide)
  have h₂ := B.answer_diff n w cuts R p d z (i := 1) (j := 2) (by decide)
  apply (z.score.correction_lip z.part (clip_mem _) (clip_mem _)
    (clip_mem _) (clip_mem _) h₁ h₂).trans
  rw [← mul_assoc, ← mul_div_assoc, show (3 : ℝ) * 2 = 6 by norm_num, mul_sum]
  exact sum_le_sum fun i _ => B.internal_le n w cuts R p d i

theorem guard_charge (z : Slot)
    (h : ¬ (B.accept n w cuts R p d z false ↔ B.accept n w cuts R p d z true)) :
    2 ≤ ∑ i, B.rowCost n w cuts R p i d := by
  by_contra hf
  apply h
  have ep (i : Fin 3) (ν : ℕ) (hν : ν = 0 ∨ ν = B.q) :
      B.hit n w cuts R p d false i ν ↔ B.hit n w cuts R p d true i ν := by
    by_contra hg
    apply hf
    have hc : changed n w cuts (B.mark p i ν)
        (B.cellLeft n w cuts R (B.mark p i ν)) (cuts i d) := by
      simpa only [changed, hit, Bool.false_eq_true, if_false, if_true] using hg
    have hrev : B.reversal n w cuts R p i ν d = 1 := if_pos hc
    apply le_trans _ (single_le_sum (f := fun i => B.rowCost n w cuts R p i d)
      (fun a _ => B.row_nonneg n w cuts R p d a) (mem_univ i))
    have hpos : 0 ≤ 6 / B.q * B.errors n w cuts R p d i :=
      mul_nonneg (by positivity) (B.errors_nonneg n w cuts R p d i)
    change 2 ≤ 2 * B.reversal n w cuts R p i 0 d + 2 * B.reversal n w cuts R p i B.q d +
      6 / B.q * B.errors n w cuts R p d i
    rcases hν with rfl | rfl
    · linarith [B.reversal_nonneg n w cuts R p d i B.q]
    · linarith [B.reversal_nonneg n w cuts R p d i 0]
  simp only [accept, fun i => ep i 0 (.inl rfl), fun i => ep i B.q (.inr rfl)]

/-- A changed membership is covered by one endpoint test. If both membership
vectors accept, the internal reversals control the two clipped arguments. -/
theorem eval_diff (z : Slot) :
    |B.eval n w cuts R p d z false - B.eval n w cuts R p d z true| ≤
      ∑ i, B.rowCost n w cuts R p i d := by
  have hb (b : Bool) : |B.raw n w cuts R p d z b| ≤ 2 :=
    z.score.correction_bound z.part (clip_mem _) (clip_mem _)
  unfold eval
  split
  · rename_i h
    split
    · exact B.raw_diff n w cuts R p d z
    · rename_i h'
      rw [sub_zero]
      exact (hb false).trans (B.guard_charge n w cuts R p d z fun he => h' (he.mp h))
  · rename_i h
    split
    · rename_i h'
      rw [zero_sub, abs_neg]
      exact (hb true).trans (B.guard_charge n w cuts R p d z fun he => h (he.mpr h'))
    · rw [sub_zero, abs_zero]
      exact sum_nonneg fun i _ => B.row_nonneg n w cuts R p d i

end Meeting

/-- Add the active contributions for each address at its own height. -/
def evaluation (s : ℕ → ℕ → Slice M) (K n : ℕ) (q₀ : ℝ)
    (height : D → ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ)
    (slot : ℕ → ℕ → M → Fin 96 → D → Slot) (base : D → ℝ) (b : Bool) (d : D) : ℝ :=
  let h := height d
  base d + ∑ k ∈ range K, ∑ m ∈ (s h k).active, ∑ p,
    ((s h k).data m).eval n (atHeight w height h) cuts (cells q₀ k) p d (slot h k m p d) b

private theorem abs_diff_sum {I : Type*} (U : Finset I) (f g e : I → ℝ)
    (he : ∀ i ∈ U, |f i - g i| ≤ e i) :
    |(∑ i ∈ U, f i) - ∑ i ∈ U, g i| ≤ ∑ i ∈ U, e i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)

/-- The fixed-tree bound of Section 3 for the explicit exact and rounded
evaluations. No pointwise error estimate is assumed. The geometric inputs
are the per-height disjoint meeting intervals and in-range mark lists. -/
theorem evaluation_bound (s : ℕ → ℕ → Slice M) (K : ℕ) (hn : 0 < n) (hq : 0 < q₀)
    (hb : ∀ d, height d < H) (hs : ∀ h < H, ∀ k < K, (s h k).Valid n)
    (w : D → ℝ) (cuts : Fin 3 → D → ℕ)
    (slot : ℕ → ℕ → M → Fin 96 → D → Slot) (base : D → ℝ) :
    let V := evaluation s K n q₀ height w cuts slot base
    (∑ d, |w d| * |V false d - V true d|) ≤ 57600 / q₀ * (∑ d, |w d|) := by
  intro V
  apply fixed_round (cuts := cuts) s K hn hq hb hs
  intro d
  unfold V evaluation
  simp only [add_sub_add_left_eq_sub]
  apply abs_diff_sum
  intro k _
  unfold Slice.cost
  apply abs_diff_sum
  intro m _
  unfold Meeting.cost
  apply abs_diff_sum
  intro p _
  exact Meeting.eval_diff _ _ _ _ _ _ _ _

end
end IntervalSums.Rounding
