/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerTransfer
public import IntervalSums.MixedNorm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From normalized errors to the sum of the largest errors

A swap at the smallest selected entry proves the common-threshold
formula. Hölder's inequality on that subset retains the ratio of
total count to support size, including at the two endpoint exponents.
-/

namespace IntervalSums.Lower
open Finset Mixed
noncomputable section

variable {J : Type} [Fintype J] {R : ℕ} {B : ℝ} {y : J → ℝ}

theorem budget_iff (hp : 0 < R) (hR : R ≤ Fintype.card J) :
    Nonempty (Budget R B y) ↔ ∀ s : Finset J, s.card = R → ∑ j ∈ s, |y j| ≤ B := by
  classical
  constructor
  · rintro ⟨c⟩ s hs
    apply (sum_le_sum (s := s) (fun j _ => c.bound j)).trans
    rw [sum_add_distrib, sum_const, hs, nsmul_eq_mul]
    exact (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => c.pos j))).trans c.cost
  intro h
  obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by simpa using hR)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (powersetCard R (univ : Finset J))
    (fun s => ∑ j ∈ s, |y j|) ⟨t, mem_powersetCard.mpr ⟨ht, ht'⟩⟩
  have hc := (mem_powersetCard.mp hs).2
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun j => |y j|) (card_pos.mp (hc.symm ▸ hp))
  have outside (j : J) (hj : j ∉ s) : |y j| ≤ |y i| := by
    have ne : j ∉ s.erase i := fun hh => hj (mem_of_mem_erase hh)
    have hcard : (insert j (s.erase i)).card = R := by
      rw [card_insert_of_notMem ne, card_erase_of_mem hi, hc]
      omega
    have he := hmax _ (mem_powersetCard.mpr ⟨subset_univ _, hcard⟩)
    rw [sum_insert ne, sum_erase_eq_sub hi] at he
    linarith
  refine ⟨⟨|y i|, (fun j => if j ∈ s then |y j| - |y i| else 0), abs_nonneg _, ?_, ?_, ?_⟩⟩
  · intro j
    split
    · exact sub_nonneg.mpr (hmin j ‹_›)
    exact le_rfl
  · intro j
    split
    · linarith
    rw [add_zero]
    exact outside j ‹_›
  · rw [sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, hc, nsmul_eq_mul]
    linarith [h s hc]

def uniform (J : Type) [Fintype J] (_ : J) : ℝ := 1 / Fintype.card J

def power : Exponent → ℝ
  | .one => 1
  | .finite p _ => 1/p
  | .infty => 0

def allowance (D R : ℕ) (p : Exponent) (ε : ℝ) : ℝ := R * ε * ((D:ℝ) / R) ^ power p

private theorem factor {d r p q : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hpq : p.HolderConjugate q) (ε : ℝ) :
    d ^ (1 / p) * ε * r ^ (1 / q) = r * ε * (d / r) ^ (1 / p) := by
  rw [Real.div_rpow hd.le hr.le, ← mul_div_assoc, eq_div_iff (by positivity)]
  have he : r ^ (1 / p) * r ^ (1 / q) = r := by
    rw [← Real.rpow_add hr, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  calc
    _ = r ^ (1 / p) * r ^ (1 / q) * ε * d ^ (1 / p) := by ring
    _ = _ := by rw [he]

variable [Nonempty J] {ε : ℝ}

theorem budget_of_primal (p : Exponent) (hp : 0 < R) (hR : R ≤ Fintype.card J)
    (h : primal id (uniform J) p y ≤ ε) :
    Nonempty (Budget R (allowance (Fintype.card J) R p ε) y) := by
  refine (budget_iff hp hR).mpr ?_
  intro s hs
  have hr : (0:ℝ) < R := by positivity
  have hd : (0:ℝ) < Fintype.card J := by positivity
  let f := delta id y
  have hn : ∀ i, 0 ≤ f i := delta_nonneg id y
  apply (sum_le_sum (s := s) (fun i _ => abs_le_delta id y i)).trans
  change ∑ i ∈ s, f i ≤ _
  cases p with
  | one =>
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)).trans
    change (∑ i, 1 / (Fintype.card J : ℝ) * f i) ≤ ε at h
    rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hd] at h
    rw [allowance, power, Real.rpow_one, show (R:ℝ) * ε * (Fintype.card J / (R:ℝ)) =
      (Fintype.card J : ℝ) * ε by field_simp]
    exact h
  | infty =>
    change maxOf f ≤ ε at h
    apply (sum_le_sum (s := s) (fun i _ => (at_le_max f i).trans h)).trans
    simp [hs, allowance, power]
  | finite p hp' =>
    have hpq := Real.HolderConjugate.conjExponent hp'
    have h₀ := hpq.pos
    have he := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := f) (g := fun _ => 1)
      hpq (fun i _ => hn i) (fun _ _ => zero_le_one)
    simp only [mul_one, Real.one_rpow, sum_const, hs, nsmul_eq_mul] at he
    apply he.trans
    rw [allowance, power, ← factor hd hr hpq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hf (i : J) : 0 ≤ f i ^ p := Real.rpow_nonneg (hn i) _
    apply (Real.rpow_le_rpow (sum_nonneg fun i _ => hf i)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)) (by positivity)).trans
    change (∑ i, 1 / (Fintype.card J : ℝ) * f i ^ p) ^ (1 / p) ≤ ε at h
    rw [← Finset.mul_sum] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← Real.mul_rpow hd.le (mul_nonneg (by positivity) (sum_nonneg fun i _ => hf i)),
      ← mul_assoc, mul_one_div_cancel hd.ne', one_mul]

theorem covers_subset {X : Type} (p : Exponent) (hp : 0 < R) (hR : R ≤ Fintype.card J)
    {P K : Set (X × (J → ℝ))} (h : Covers id (uniform J) p ε P K) :
    P ⊆ enlarge R (allowance (Fintype.card J) R p ε) K := by
  rintro ⟨x,C⟩ hz
  obtain ⟨C',hC,he⟩ := h x C hz
  exact ⟨C',hC,budget_of_primal p hp hR he⟩

end
end IntervalSums.Lower
