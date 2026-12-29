/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import IntervalSums.SixMarks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joint laws of a list of labels

Section 9 allows a different number of bins for each slot. A complete
request for a proposed label vector sees only the two neighboring tests
of each slot. The laws of different such requests need agree on the
individual joint tail masses, and need not have a common realization.
We derive both positivity and the exact joint tails by finite differences.
-/
namespace IntervalSums.Labels
open Finset Flow Classical
noncomputable section

variable {I : Type} [Fintype I] {q : I → ℕ}
abbrev Label (q : I → ℕ) := ∀ i, Fin (q i)
abbrev Cut (q : I → ℕ) := ∀ i, Fin (q i + 1)

def delta (a b : ℕ) : ℝ := if a = b then 1 else 0
def coeff {n : ℕ} (x : Fin n) (y : Fin (n+1)) :=
  delta x.val y.val - delta (x.val+1) y.val

def atom (C : Cut q → ℝ) (x : Label q) :=
  ∑ y, C y * ∏ i, coeff (x i) (y i)

def tail (a : Cut q) (x : Label q) := ∏ i, if (a i).val ≤ (x i).val then (1:ℝ) else 0

def moments (L : Law (Label q)) (a : Cut q) := L.avg (tail a)

structure Local (C : Cut q → ℝ) : Prop where
  last : ∀ a i, (a i).val = q i → C a = 0
  corners : ∀ x : Label q, ∃ L : Law (I → Bool → ℝ),
    L.Supports (fun v => ∀ i, v i true ≤ v i false) ∧
    ∀ a : Cut q, (∀ i, a i = (x i).castSucc ∨ a i = (x i).succ) →
      C a = L.avg fun v => ∏ i, if a i = (x i).castSucc then v i false else v i true

variable {C : Cut q → ℝ}

theorem extract {n : ℕ} (x : Fin n) (f : Fin (n+1) → ℝ) :
    ∑ y, f y * coeff x y = f x.castSucc - f x.succ := by
  have he (y : Fin (n+1)) : coeff x y =
      (if x.castSucc = y then 1 else 0) - (if x.succ = y then 1 else 0) := by
    simp [coeff,delta,Fin.ext_iff]
  simp [he,mul_sub,mul_ite,sum_sub_distrib]

theorem evaluate (x : Label q) (L : Law (I → Bool → ℝ))
    (h : ∀ a : Cut q, (∀ i, a i = (x i).castSucc ∨ a i = (x i).succ) →
      C a = L.avg fun v => ∏ i, if a i = (x i).castSucc then v i false else v i true) :
    atom C x = L.avg (fun v => ∏ i, (v i false - v i true)) := by
  let f (v : I → Bool → ℝ) (i : I) (y : Fin (q i+1)) :=
    if y = (x i).castSucc then v i false else v i true
  have he (a : Cut q) : C a * (∏ i, coeff (x i) (a i)) =
      L.avg (fun v => ∏ i, f v i (a i) * coeff (x i) (a i)) := by
    simp_rw [prod_mul_distrib]
    simp only [Law.avg, ← mul_assoc, ← sum_mul]
    by_cases ha : ∀ i, a i = (x i).castSucc ∨ a i = (x i).succ
    · exact congrArg (· * _) (h a ha)
    · push Not at ha
      obtain ⟨i,h₁,h₂⟩ := ha
      have hz : (∏ i, coeff (x i) (a i)) = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp only [coeff,delta,if_neg (show (x i).val ≠ (a i).val from
          fun e => h₁ (Fin.ext e.symm)),if_neg (show (x i).val+1 ≠ (a i).val from
          fun e => h₂ (Fin.ext e.symm)),sub_zero]
      simp [hz]
  unfold atom
  simp_rw [he]
  rw [← Law.avg_sum]
  apply Law.avg_congr
  intro j _
  rw [← Fintype.prod_sum (fun i y => f (L.draw j) i y * coeff (x i) y)]
  refine prod_congr rfl fun i _ => ?_
  rw [extract]
  simp [f,ne_of_gt Fin.castSucc_lt_succ]

theorem Local.nonneg (h : Local C) (x : Label q) : 0 ≤ atom C x := by
  obtain ⟨L,hs,hh⟩ := h.corners x
  rw [evaluate x L hh]
  exact L.avg_nonneg fun j hj => prod_nonneg fun i _ => sub_nonneg.mpr (hs j hj i)

def law (h : Local C) : Law (Label q) :=
  ⟨Label q,inferInstance,atom C,h.nonneg,id⟩

theorem single_tail {n : ℕ} (a y : Fin (n+1)) :
    (∑ x : Fin n, coeff x y * (if a.val ≤ x.val then 1 else 0)) =
      delta a.val y.val - delta n y.val := by
  simp only [mul_ite,mul_one,mul_zero,coeff]
  exact Six.sum_tail (fun j => delta j y.val) a.val (Nat.le_of_lt_succ a.isLt)

theorem recover (h : Local C) (a : Cut q) :
    (law h).avg (tail a) = C a := by
  change ∑ x, atom C x * tail a x = _
  simp only [atom,tail,sum_mul,mul_assoc]
  rw [sum_comm]
  have hsum (y : Cut q) : (∑ x : Label q, C y * ((∏ i, coeff (x i) (y i)) *
      ∏ i, if (a i).val ≤ (x i).val then 1 else 0)) = if a = y then C y else 0 := by
    rw [← mul_sum]
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => coeff x (y i) *
      (if (a i).val ≤ x.val then 1 else 0))]
    simp_rw [single_tail]
    by_cases hz : ∃ i, (y i).val = q i
    · obtain ⟨i,hi⟩ := hz
      simp [h.last y i hi]
    · push Not at hz
      have he (i) : delta (q i) (y i).val = 0 := if_neg (Ne.symm (hz i))
      simp only [he,sub_zero]
      simp only [delta,Fin.val_inj,prod_ite_zero,mem_univ,forall_const,prod_const_one]
      simp [← funext_iff]
  simp_rw [hsum]
  simp

theorem from_law (L : Law (Label q)) : Local (moments L) where
  last a i ha := by
    have h (x : Label q) : tail a x = 0 := by
      exact prod_eq_zero (mem_univ i) (if_neg (by rw [ha]; exact not_le.mpr (x i).isLt))
    simp [moments,Law.avg,h]
  corners x := by
    let read (w : Label q) (i : I) (b : Bool) :=
      if (if b then (x i).val+1 else (x i).val) ≤ (w i).val then (1:ℝ) else 0
    refine ⟨L.map read,?_,?_⟩
    · intro j _ i
      change read (L.draw j) i true ≤ read (L.draw j) i false
      simp only [read,Bool.false_eq_true,↓reduceIte]
      split_ifs <;> first | norm_num; done | omega
    · intro a ha
      rw [moments,Law.map_avg]
      apply L.avg_congr
      intro j _
      refine prod_congr rfl fun i _ => ?_
      rcases ha i with he|he <;> simp [he,read,ne_of_gt Fin.castSucc_lt_succ]

theorem mass (h : Local C) : (law h).avg (fun _ => 1) = C (fun _ => 0) := by
  rw [← recover h]
  congr 1
  funext x
  simp [tail]

theorem atom_moments (L : Law (Label q)) (x : Label q) :
    atom (moments L) x = L.avg fun y => if x = y then 1 else 0 := by
  unfold atom moments
  simp only [Law.avg,tail,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  congr 1
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y =>
    (if y.val ≤ (L.draw j i).val then (1:ℝ) else 0) * coeff (x i) y)]
  have he (i : I) :
      ∑ y : Fin (q i+1), (if y.val ≤ (L.draw j i).val then (1:ℝ) else 0) * coeff (x i) y =
      if x i = L.draw j i then 1 else 0 := by
    rw [extract]
    simp only [Fin.val_castSucc,Fin.val_succ,← Fin.val_inj]
    split_ifs <;> first | norm_num; done | omega
  simp_rw [he]
  simp [prod_ite_zero,← funext_iff]

/-- Every expected output is a linear expression in the tail table.
In particular its value is independent of the representing measure. -/
theorem inversion (L : Law (Label q)) (f : Label q → ℝ) :
    ∑ x, atom (moments L) x * f x = L.avg f := by
  simp_rw [atom_moments]
  simp only [Law.avg,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul,mul_ite]

theorem unique {L R : Law (Label q)} (e : moments L = moments R) (f : Label q → ℝ) :
    L.avg f = R.avg f := by rw [← inversion L, ← inversion R, e]

end
end IntervalSums.Labels
