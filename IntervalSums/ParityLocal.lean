/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Cube
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local positivity from parity expansion

Sum the characters of *all short certificates* on the original variables.
When a test only depends on the variables in U, a bit flip cancels each
certificate whose boundary leaves U. The remaining certificates form a
group, so their character sum is either zero or their cardinality. This
avoids any choice of a local basis. Boundary injectivity also controls the
point masses before the auxiliary bits are attached.
-/
namespace IntervalSums.Lower.Parity
open Finset
open scoped symmDiff
noncomputable section

variable {N M k : ℕ} (I : Fin M → Finset (Fin N)) (c : Bits M)

def boundary (J : Finset (Fin M)) :=
  univ.filter fun i => Odd (J.filter fun e => i ∈ I e).card

def Expands (k : ℕ) : Prop :=
  ∀ J : Finset (Fin M), J.card ≤ 12 * k → J.card ≤ 2 * (boundary I J).card

def short (M k : ℕ) : Finset (Finset (Fin M)) := univ.filter fun J => J.card ≤ 6 * k

def visible (k : ℕ) (U : Finset (Fin N)) :=
  (short M k).filter fun J => boundary I J ⊆ U

def signBit (b : Bool) : ℝ := if b then -1 else 1

def factor (z : Bits N) (e : Fin M) := signBit (c e) * ∏ i ∈ I e, signBit (z i)

def charge (z : Bits N) (J : Finset (Fin M)) := ∏ e ∈ J, factor I c z e

def localSum (k : ℕ) (U : Finset (Fin N)) (z : Bits N) :=
  ∑ J ∈ visible I k U, charge I c z J

def raw (k : ℕ) (z : Bits N) := (∑ J ∈ short M k, charge I c z J) / 2^N

def Local (U : Finset (Fin N)) (f : Bits N → ℝ) :=
  ∀ z y : Bits N, (∀ i ∈ U, z i = y i) → f z = f y

@[simp] theorem mem_short {J : Finset (Fin M)} : J ∈ short M k ↔ J.card ≤ 6*k := by
  simp [short]

@[simp] theorem mem_visible {J : Finset (Fin M)} {U : Finset (Fin N)} :
    J ∈ visible I k U ↔ J.card ≤ 6*k ∧ boundary I J ⊆ U := by
  simp [visible]

@[simp] theorem mem_boundary {J : Finset (Fin M)} {i : Fin N} :
    i ∈ boundary I J ↔ Odd (J.filter fun e => i ∈ I e).card := by
  simp [boundary]

@[simp] theorem boundary_empty : boundary I ∅ = ∅ := by
  ext
  simp

@[simp] theorem boundary_singleton (e : Fin M) : boundary I {e} = I e := by
  ext i
  by_cases hi : i ∈ I e <;> simp [filter_singleton, hi, Nat.odd_iff]

private theorem diff_eq {α : Type} [DecidableEq α] (A B : Finset α) :
    A ∆ B = (A ∪ B) \ (A ∩ B) := by
  ext
  simp [mem_symmDiff]
  tauto

private theorem diff_card {α : Type} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have H := card_sdiff_add_card_inter (A ∪ B) (A ∩ B)
  rw [inter_eq_right.mpr (inter_subset_left.trans subset_union_left)] at H
  rw [diff_eq]
  have := card_union_add_card_inter A B
  omega

theorem boundary_diff (A B : Finset (Fin M)) :
    boundary I (A ∆ B) = boundary I A ∆ boundary I B := by
  ext i
  let f := fun e => i ∈ I e
  have h : (A ∆ B).filter f = (A.filter f) ∆ (B.filter f) := by
    ext e
    simp [mem_symmDiff]
    tauto
  rw [mem_symmDiff, mem_boundary, mem_boundary, mem_boundary, h]
  have := diff_card (A.filter f) (B.filter f)
  simp only [Nat.odd_iff]
  unfold f at *
  omega

variable {I}

theorem unique_boundary (hI : Expands I k) : Set.InjOn (boundary I) (short M k) := by
  intro A hA B hB he
  change A ∈ short M k at hA
  change B ∈ short M k at hB
  have h₁ := mem_short.mp hA
  have h₂ := mem_short.mp hB
  have h := hI (A ∆ B) (by have := diff_card A B; omega)
  rw [boundary_diff, he, Finset.symmDiff_eq_empty.mpr rfl, card_empty, mul_zero] at h
  exact Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))

theorem visible_closed (hI : Expands I k) {U : Finset (Fin N)} (hU : U.card ≤ 3*k)
    {A B : Finset (Fin M)} (hA : A ∈ visible I k U) (hB : B ∈ visible I k U) :
    A ∆ B ∈ visible I k U := by
  rw [mem_visible] at hA hB ⊢
  have hs : boundary I (A ∆ B) ⊆ U := by
    rw [boundary_diff]
    exact symmDiff_subset_union.trans (union_subset hA.2 hB.2)
  have h := hI (A ∆ B) (by have := diff_card A B; omega)
  have := card_le_card hs
  exact ⟨by omega, hs⟩

variable (I)

@[simp] theorem abs_signBit (b : Bool) : |signBit b| = 1 := by cases b <;> simp [signBit]

@[simp] theorem abs_factor (z : Bits N) (e : Fin M) :
    |factor I c z e| = 1 := by simp [factor, abs_mul, Finset.abs_prod]

@[simp] theorem abs_charge (z : Bits N) (J : Finset (Fin M)) :
    |charge I c z J| = 1 := by simp [charge, Finset.abs_prod]

theorem charge_diff (z : Bits N) (A B : Finset (Fin M)) :
    charge I c z (A ∆ B) = charge I c z A * charge I c z B := by
  have hm : charge I c z (A ∩ B) * charge I c z (A ∩ B) = 1 := by
    rw [← sq, ← sq_abs, abs_charge, one_pow]
  unfold charge at *
  rw [← prod_union_inter, diff_eq]
  have hs : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  rw [← prod_sdiff (f := factor I c z) hs, mul_assoc, hm, mul_one]

def toggle (z : Bits N) (i : Fin N) : Bits N := Function.update z i (!(z i))

@[simp] theorem toggle_ne {i j : Fin N} (h : j ≠ i) (z : Bits N) :
    toggle z i j = z j := Function.update_of_ne h _ _

@[simp] theorem toggle_twice (z : Bits N) (i : Fin N) : toggle (toggle z i) i = z := by
  ext j
  by_cases h : j = i
  · subst j
    simp [toggle]
  · simp [h]

theorem factor_toggle (z : Bits N) (i : Fin N) (e : Fin M) :
    factor I c (toggle z i) e = factor I c z e * (if i ∈ I e then -1 else 1) := by
  have h (j : Fin N) :
      signBit (toggle z i j) = signBit (z j) * (if j = i then -1 else 1) := by
    by_cases hj : j = i
    · subst j
      cases hz : z i <;> simp [toggle, hz, signBit]
    · simp [hj]
  simp only [factor, h, prod_mul_distrib, prod_ite_eq', mul_assoc]

theorem charge_toggle (z : Bits N) (i : Fin N) (J : Finset (Fin M))
    (hi : i ∈ boundary I J) : charge I c (toggle z i) J = -charge I c z J := by
  simp only [charge, factor_toggle, prod_mul_distrib]
  rw [← prod_filter, prod_const, ((mem_boundary I).mp hi).neg_one_pow, mul_neg_one]

theorem nonlocal_cancel {U : Finset (Fin N)} {f : Bits N → ℝ} (hf : Local U f)
    {J : Finset (Fin M)} (hJ : ¬boundary I J ⊆ U) :
    ∑ z : Bits N, charge I c z J * f z = 0 := by
  obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp hJ
  apply sum_involution (fun z _ => toggle z i)
  · intro z _
    have he := hf z (toggle z i) fun j hj =>
      (toggle_ne (show j ≠ i by rintro rfl; exact hu hj) z).symm
    rw [charge_toggle I c z i J hi, ← he, neg_mul, add_neg_cancel]
  · intro z _ _ he
    have := congrFun he i
    simp [toggle] at this
  · intro _ _
    exact mem_univ _
  · intro z _
    exact toggle_twice z i

theorem raw_local {U : Finset (Fin N)} {f : Bits N → ℝ} (hf : Local U f) :
    ∑ z, raw I c k z * f z = (∑ z, localSum I c k U z * f z) / 2^N := by
  simp only [raw, localSum, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Bits N)))]
  symm
  unfold visible
  apply sum_subset (filter_subset _ _)
  intro J hJ hn
  exact nonlocal_cancel I c hf (fun h => hn (mem_filter.mpr ⟨hJ,h⟩))

variable {I}

theorem raw_bound (hI : Expands I k) (z : Bits N) : |raw I c k z| ≤ 1 := by
  have hc : (short M k).card ≤ 2^N := by
    have h := card_le_card_of_injOn (t := univ) (boundary I) (fun _ _ => mem_univ _)
      (unique_boundary hI)
    simpa [Fintype.card_finset] using h
  rw [raw, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^N), div_le_one (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_charge, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

theorem raw_mass (hI : Expands I k) : ∑ z, raw I c k z = 1 := by
  have he : visible I k ∅ = {∅} := by
    ext J
    simp only [mem_visible, mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      have h := hI J (by omega)
      have := card_le_card h₂
      rw [card_empty] at this
      exact card_eq_zero.mp (by omega)
    · rintro rfl
      simp
  have h := raw_local (k := k) I c (U := ∅) (f := fun _ => 1) (fun _ _ _ => rfl)
  simpa [localSum, he, charge, Bits, Fintype.card_fun] using h

theorem localSum_mul (hI : Expands I k) {U : Finset (Fin N)} (hU : U.card ≤ 3*k)
    (z : Bits N) {J : Finset (Fin M)} (hJ : J ∈ visible I k U) :
    localSum I c k U z = localSum I c k U z * charge I c z J := by
  unfold localSum
  rw [sum_mul]
  symm
  apply sum_bij' (fun A _ => A ∆ J) (fun A _ => A ∆ J)
  · exact fun _ hA => visible_closed hI hU hA hJ
  · exact fun _ hA => visible_closed hI hU hA hJ
  · exact fun A _ => symmDiff_symmDiff_cancel_right J A
  · exact fun A _ => symmDiff_symmDiff_cancel_right J A
  · exact fun A _ => (charge_diff I c z A J).symm

theorem localSum_vanish (hI : Expands I k) {U : Finset (Fin N)} (hU : U.card ≤ 3*k)
    (z : Bits N) {J : Finset (Fin M)} (hJ : J ∈ visible I k U)
    (hn : charge I c z J ≠ 1) : localSum I c k U z = 0 := by
  have h := localSum_mul c hI hU z hJ
  by_contra he
  exact hn (mul_left_cancel₀ he (h.symm.trans (mul_one _).symm))

theorem localSum_nonneg (hI : Expands I k) {U : Finset (Fin N)} (hU : U.card ≤ 3*k)
    (z : Bits N) : 0 ≤ localSum I c k U z := by
  by_cases H : ∀ J ∈ visible I k U, charge I c z J = 1
  · exact sum_nonneg fun J hJ => zero_le_one.trans_eq (H J hJ).symm
  push Not at H
  obtain ⟨J,hJ,hne⟩ := H
  exact (localSum_vanish c hI hU z hJ hne).ge

theorem raw_positive (hI : Expands I k) {U : Finset (Fin N)} (hU : U.card ≤ 3*k)
    {f : Bits N → ℝ} (hf : Local U f) (hn : ∀ z, 0 ≤ f z) :
    0 ≤ ∑ z, raw I c k z * f z := by
  rw [raw_local I c hf]
  exact div_nonneg (sum_nonneg fun z _ => mul_nonneg (localSum_nonneg c hI hU z) (hn z))
    (by positivity)

/-- Each equation is enforced by its own singleton certificate. -/
theorem raw_satisfies (hI : Expands I k) (hk : 1 ≤ k) (e : Fin M)
    (he : (I e).card ≤ 3*k) {f : Bits N → ℝ} (hf : Local (I e) f)
    (hz : ∀ z, factor I c z e = 1 → f z = 0) : ∑ z, raw I c k z * f z = 0 := by
  rw [raw_local I c hf]
  suffices h : (∑ z, localSum I c k (I e) z * f z) = 0 by rw [h, zero_div]
  refine sum_eq_zero fun z _ => ?_
  by_cases ht : factor I c z e = 1
  · rw [hz z ht, mul_zero]
  · have hs : ({e} : Finset (Fin M)) ∈ visible I k (I e) := by
      rw [mem_visible, boundary_singleton, card_singleton]
      exact ⟨by omega, Subset.rfl⟩
    rw [localSum_vanish c hI he z hs (by simpa [charge] using ht), zero_mul]

end
end IntervalSums.Lower.Parity
