/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ThresholdProduct
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing one nonnegative rectangle against a signed measure

Instead of explicitly listing all ternary patterns, split off the first
bit of the measure. The common part retains the positivity order. Fixing
a bit costs one degree and gains a factor θ in the energy estimate.
-/
namespace IntervalSums.Lower.Prefix
open Flow Finset Classical
noncomputable section

variable {m A k : ℕ} {θ B : ℝ} (φ : Bits (m+1) → ℝ)

def project (s : Option Bool) (z : Bits m) :=
  match s with
  | none => φ (cons true z) + φ (cons false z)
  | some b => φ (cons b z)

theorem project_le (h : ∀ z, |φ z| ≤ B) (s : Option Bool) (z : Bits m) :
    |project φ s z| ≤ 2 * B := by
  cases s with
  | none => exact (abs_add_le ..).trans ((add_le_add (h _) (h _)).trans_eq (by ring))
  | some b => exact (h (cons b z)).trans (by linarith [(abs_nonneg _).trans (h (cons b z))])

theorem sum_cons (f : Bits (m+1) → ℝ) :
    ∑ z, f z = ∑ z : Bits m, (f (cons true z) + f (cons false z)) := by
  rw [← (Fin.consEquiv (n := m) (fun _ => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  rfl

theorem project_cylinder (s : Option Bool) (σ : Pattern m) :
    cylinder (project φ s) σ = cylinder φ (cons s σ) := by
  unfold cylinder
  rw [sum_cons]
  refine sum_congr rfl fun z _ => ?_
  have eq (b : Bool) : Fits (cons s σ) (cons b z) ↔ (∀ c, s = some c → b = c) ∧ Fits σ z := by
    simp [Fits,Fin.forall_fin_succ]
  rw [eq,eq]
  rcases s with _|(_|_) <;> by_cases hz : Fits σ z <;> simp [hz,project]

theorem arity_cons (s : Option Bool) (σ : Pattern m) :
    arity (cons s σ) = (if s = none then 0 else 1) + arity σ := by
  simp [arity,card_filter,Fin.sum_univ_succ]

def pos (φ : Bits m → ℝ) (k : ℕ) :=
  ∀ σ, arity σ < k → 0 ≤ cylinder φ σ

theorem project_pos (h : pos φ k) (s : Option Bool) :
    pos (project φ s) (if s = none then k else k-1) := by
  intro σ hσ
  rw [project_cylinder]
  apply h
  rw [arity_cons]
  split_ifs at * <;> omega

variable {X : Type 1} (S : Scheme A θ) (L : Law X)

def signed (φ : Bits m → ℝ) (h : X → Test m A → ℝ) (g : X → Col m A → ℝ) :=
  ∑ z, φ z * rect S L h g z

theorem signed_split (h : X → Test (m+1) A → ℝ) (g : X → Col (m+1) A → ℝ) :
    signed S L φ h g =
      ∑ s, signed S (expose S L) (project φ s) (next h) (step g s) := by
  unfold signed
  rw [sum_cons,sum_comm (s := (univ : Finset (Option Bool)))]
  refine sum_congr rfl fun z _ => ?_
  rw [rect_split,rect_split,Fintype.sum_option,Fintype.sum_bool]
  simp only [project]
  ring

theorem rect_zero (hL : L.Normal) (h : X → Test 0 A → ℝ) (g : X → Col 0 A → ℝ)
    (hh : ∀ x r, h x r ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x w, 0 ≤ g x w)
    {c : ℝ} (hc : 0 ≤ c) (he : energy S L g ≤ c^2) (z : Bits 0) :
    rect S L h g z ∈ Set.Icc (0:ℝ) c := by
  simp only [energy,columns,Law.pure_avg,sq] at he
  simp only [rect,joint,Law.pure_avg]
  constructor
  · exact L.avg_nonneg fun _ _ => mul_nonneg (hh _ _).1 (hg _ _)
  · apply (L.avg_mono (g := fun x => g x Fin.elim0)
      fun i _ => mul_le_of_le_one_left (hg _ _) (hh _ _).2).trans
    have hj := (jensen hL (fun x => g x Fin.elim0)).trans he
    exact le_of_sq_le_sq hj hc

theorem signed_zero (φ : Bits 0 → ℝ) (hφ : ∀ z, |φ z| ≤ B) (hB : 0 ≤ B)
    (hp : pos φ k) (hL : L.Normal) (h : X → Test 0 A → ℝ) (g : X → Col 0 A → ℝ)
    (hh : ∀ x r, h x r ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x w, 0 ≤ g x w)
    {c : ℝ} (hc : 0 ≤ c) (he : energy S L g ≤ c^2) (ht : 0 ≤ θ) :
    -(B * 6^0 * θ^k * c) ≤ signed S L φ h g := by
  let z : Bits 0 := Fin.elim0
  have hr := rect_zero S L hL h g hh hg hc he z
  rw [signed,Fintype.sum_unique]
  change _ ≤ φ z * rect S L h g z
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    rw [← neg_mul]
    exact (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr hB)).trans
      (mul_le_mul_of_nonneg_right (abs_le.mp (hφ z)).1 hr.1)
  | succ k =>
    have ht' : 0 ≤ φ z := by
      have ha := hp (fun _ => none) (by simp [arity])
      rw [cylinder,Fintype.sum_unique,if_pos (by simp [Fits])] at ha
      exact ha
    exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg ht' hr.1)

theorem signed_lower (ht : 0 ≤ θ) (ht' : θ ≤ 1) (φ : Bits m → ℝ)
    (hφ : ∀ z, |φ z| ≤ B) (hB : 0 ≤ B) (hp : pos φ k) (hL : L.Normal)
    (h : X → Test m A → ℝ) (g : X → Col m A → ℝ)
    (hh : ∀ x r, h x r ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x w, 0 ≤ g x w)
    {c : ℝ} (hc : 0 ≤ c) (he : energy S L g ≤ c^2) :
    -(B * 6^m * θ^k * c) ≤ signed S L φ h g := by
  induction m generalizing X B k c with
  | zero => exact signed_zero S L φ hφ hB hp hL h g hh hg hc he ht
  | succ m ih =>
    rw [signed_split]
    have aux (s : Option Bool) :
        -(2 * B * 6^m * θ^k * c) ≤
          signed S (expose S L) (project φ s) (next h) (step g s) := by
      have hf : 0 ≤ factor θ s := by cases s <;> simp [factor,ht]
      have hstep : ∀ x w, 0 ≤ step g s x w :=
        fun x w => part_nonneg _ (g := fun a => g x.1 (cons a w)) (fun _ => hg _ _) x.2
      have hx := (step_energy S L g hg s).trans
        (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      rw [← mul_pow] at hx
      apply le_trans _ (ih _ _ (project_le φ hφ s) (by positivity) (project_pos φ hp s)
        (expose_normal S L hL) (next h) (step g s) (fun x r => hh x.1 _) hstep
        (mul_nonneg hf hc) hx)
      cases s with
      | none => simp [factor]
      | some b =>
        cases k with
        | zero =>
          simp only [factor,reduceCtorEq,↓reduceIte,Nat.zero_sub,pow_zero,mul_one]
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc ht') (by positivity)
        | succ k => simp only [factor,reduceCtorEq,↓reduceIte,Nat.add_sub_cancel,pow_succ]; exact le_of_eq (by ring)
    apply le_trans _ (sum_le_sum (s := univ) (fun s _ => aux s))
    rw [Fintype.sum_option,Fintype.sum_bool,pow_succ]
    exact le_of_eq (by ring)

end
end IntervalSums.Lower.Prefix
