/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow
public import IntervalSums.LowerCounts
public import IntervalSums.Cube
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prefix comparisons, one coordinate

Give total weight one to each level of the complete binary tree. Every
internal node is a threshold separating its two children. Averaging over
those nodes gives an energy identity by telescoping the two conditional
means at each split.
-/
namespace IntervalSums.Lower.Prefix
open Finset Flow
noncomputable section

variable {X : Type*} {Y : Type*} {A H : ℕ}

def join (L R : Law X) : Law X :=
  Law.mix (fun _ : Bool => 1) (by simp) (fun b => if b then L else R)

def times (L : Law X) (c : ℝ) (hc : 0 ≤ c) : Law X :=
  ⟨L.Ω, L.finite, fun i => c * L.weight i, fun i => mul_nonneg hc (L.nonneg i), L.draw⟩

def half (L R : Law X) := times (join L R) (1/2) (by norm_num)

@[simp] theorem join_avg (L R : Law X) (f : X → ℝ) :
    (join L R).avg f = L.avg f + R.avg f := by
  simp [join]

@[simp] theorem times_avg (L : Law X) (c : ℝ) (hc : 0 ≤ c) (f : X → ℝ) :
    (times L c hc).avg f = c * L.avg f := by
  simp only [Law.avg, times, mul_sum, mul_assoc]

@[simp] theorem half_avg (L R : Law X) (f : X → ℝ) :
    (half L R).avg f = (L.avg f + R.avg f)/2 := by simp [half]; ring

theorem swap (L : Law X) (R : Law Y) (f : X → Y → ℝ) :
    L.avg (fun x => R.avg (f x)) = R.avg (fun y => L.avg fun x => f x y) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mul_avg (L : Law X) (a : ℝ) (f : X → ℝ) :
    L.avg (fun x => a * f x) = a * L.avg f := by
  simp only [Law.avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem jensen {L : Law X} (hn : L.Normal) (g : X → ℝ) :
    (L.avg g)^2 ≤ L.avg (fun x => g x ^ 2) := by
  have h := L.avg_nonneg (f := fun x => (g x - L.avg g)^2) fun _ _ => sq_nonneg _
  have he (x : X) : (g x - L.avg g)^2 = g x ^ 2 - 2 * L.avg g * g x + (L.avg g)^2 := by ring
  simp_rw [he] at h
  rw [L.avg_add,L.avg_sub,mul_avg,L.avg_const hn] at h
  linarith

structure Probe (A : ℕ) where
  cut : Threshold A
  side : Bool → Law (Fin A)
  normal : ∀ b, (side b).Normal
  realizes : ∀ b, (side b).Supports fun w => bit cut w = if b then 1 else 0

def put (b : Bool) (x : Fin A) : Fin (A*2) :=
  ⟨if b then x.val else A + x.val, by split <;> omega⟩

def root (ha : 0 < A) (L : Law (Fin A)) (hn : L.Normal) : Probe (A*2) where
  cut := ⟨A-1, by omega⟩
  side b := L.map (put b)
  normal _ := hn
  realizes b := by
    intro i _
    change bit _ (put b (L.draw i)) = _
    cases b <;> simp only [bit,put,Bool.false_eq_true,↓reduceIte] <;> split <;> first | rfl | omega

def embed (a : Bool) (t : Probe A) : Probe (A*2) where
  cut := ⟨if a then t.cut.val else A + t.cut.val, by have := t.cut.isLt; split <;> omega⟩
  side b := (t.side b).map (put a)
  normal b := t.normal b
  realizes b := by
    intro i hi
    have h := t.realizes b i hi
    change bit _ (put a ((t.side b).draw i)) = _
    cases a <;> simpa [bit, put] using h

def sq (g : X → ℝ) := fun x => g x ^ 2

def both (g : Fin A → ℝ) (t : Probe A) :=
  ((t.side true).avg g + (t.side false).avg g)/2

def diff (g : Fin A → ℝ) (t : Probe A) :=
  ((t.side true).avg g - (t.side false).avg g)^2

/-- An unnormalized law of probes, with one unit of mass per level. -/
theorem telescope (H : ℕ) :
    ∃ (L : Law (Fin (2^H))) (R : Law (Probe (2^H))), L.Normal ∧
      R.avg (fun _ => 1) = H ∧
      (∀ g, R.avg (both g) = H * L.avg g) ∧
      (∀ g, R.avg (diff g) = 4 * (L.avg (sq g) - (L.avg g)^2)) := by
  induction H with
  | zero =>
    refine ⟨Law.pure ⟨0,by decide⟩, Law.empty _, ?_, ?_, ?_, ?_⟩ <;>
      simp [Law.Normal, Law.avg, Law.pure, Law.empty, sq]
  | succ H ih =>
    obtain ⟨L,R,hn,hm,hb,hd⟩ := ih
    rw [pow_succ]
    let r := root (by positivity) L hn
    refine ⟨half (L.map (put true)) (L.map (put false)),
      join (Law.pure r) (half (R.map (embed true)) (R.map (embed false))), ?_, ?_, ?_, ?_⟩
    · simp only [Law.Normal,half_avg,Law.map_avg]
      rw [show L.avg (fun _ => 1) = 1 from hn]
      norm_num
    · simp only [join_avg,half_avg,Law.pure_avg,Law.map_avg,hm,Nat.cast_succ]
      ring
    · intro g
      have hh (a) : (fun t => both g (embed a t)) = both (g ∘ put a) := rfl
      simp only [join_avg,half_avg,Law.pure_avg,Law.map_avg,hh,hb,Nat.cast_succ]
      simp only [r,root,both,Law.map_avg,Function.comp_def]
      ring
    · intro g
      have hh (a) : (fun t => diff g (embed a t)) = diff (g ∘ put a) := rfl
      simp only [join_avg,half_avg,Law.pure_avg,Law.map_avg,hh,hd]
      simp only [r,root,diff,Law.map_avg,Function.comp_def]
      unfold sq
      ring

def component (s : Option Bool) (x y : ℝ) :=
  match s with
  | none => min x y
  | some true => max (x-y) 0
  | some false => max (y-x) 0

def part (s : Option Bool) (g : Fin A → ℝ) (t : Probe A) :=
  component s ((t.side true).avg g) ((t.side false).avg g)

theorem split (b : Bool) (g : Fin A → ℝ) (t : Probe A) :
    (t.side b).avg g = part none g t + part (some b) g t := by
  cases b <;> simp only [part, component]
  all_goals rcases le_total ((t.side true).avg g) ((t.side false).avg g) with h|h
  all_goals simp only [min_def,max_def]; split_ifs <;> linarith

theorem part_nonneg (s : Option Bool) {g : Fin A → ℝ} (hg : ∀ i, 0 ≤ g i) (t : Probe A) :
    0 ≤ part s g t := by
  have hh (b) := (t.side b).avg_nonneg (f := g) fun _ _ => hg _
  match s with
  | none => exact le_min (hh _) (hh _)
  | some true | some false => exact le_max_right _ _

theorem min_le (g : Fin A → ℝ) (hg : ∀ i, 0 ≤ g i) (t : Probe A) :
    part none g t ^ 2 ≤ both (sq g) t := by
  have h (b) : part none g t ^ 2 ≤ (t.side b).avg (sq g) := by
    refine le_trans ?_ (jensen (t.normal b) g)
    apply pow_le_pow_left₀ (part_nonneg _ hg _) _ 2
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  unfold both
  linarith [h true,h false]

theorem pos_le (b : Bool) (g : Fin A → ℝ) (t : Probe A) :
    part (some b) g t ^ 2 ≤ diff g t := by
  cases b <;> simp only [diff,part,component,max_def] <;> split
    <;> first | (rw [zero_pow (by decide)]; exact sq_nonneg _) | exact le_of_eq (by ring)

def factor (θ : ℝ) : Option Bool → ℝ
  | none => 1
  | some _ => θ

structure Scheme (A : ℕ) (θ : ℝ) where
  col : Law (Fin A)
  row : Law (Probe A)
  cols : col.Normal
  rows : row.Normal
  energy : ∀ (s : Option Bool) (g : Fin A → ℝ), (∀ i, 0 ≤ g i) →
    row.avg (sq (part s g)) ≤ (factor θ s)^2 * col.avg (sq g)

/-- The common part is a contraction. Either remainder gains 2/√H. -/
theorem scheme (H : ℕ) (hH : 0 < H) : Nonempty (Scheme (2^H) (2 / Real.sqrt H)) := by
  obtain ⟨L,R,hn,hm,hb,hd⟩ := telescope H
  have hp : (0:ℝ) < H := by positivity
  refine ⟨L, times R (1/H) (by positivity), hn, ?_, ?_⟩
  · rw [Law.Normal,times_avg,hm]
    field_simp
  · intro s g hg
    rw [times_avg]
    cases s with
    | none =>
      apply (mul_le_mul_of_nonneg_left (R.avg_mono (f := sq (part none g))
        (g := both (sq g)) (fun _ _ => min_le g hg _)) (by positivity : 0 ≤ 1/(H:ℝ))).trans
      rw [hb,factor]
      field_simp
      simp
    | some b =>
      apply (mul_le_mul_of_nonneg_left (R.avg_mono (f := sq (part (some b) g))
        (g := diff g) (fun _ _ => pos_le b g _)) (by positivity : 0 ≤ 1/(H:ℝ))).trans
      rw [hd,factor,div_pow,Real.sq_sqrt hp.le]
      field_simp
      nlinarith [sq_nonneg (L.avg g)]

end
end IntervalSums.Lower.Prefix
