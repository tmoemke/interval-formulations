/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ListCode
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Number of retained nodes in a pruned anchor description

Write q = 2^m and choose b with q ≤ s·2^b. The first m levels cost at
most s·(b+2) internal nodes. At greater depths the split rule, disjoint
mark sets, and pruning to s selected marks give an integral bound of
8·floor(sqrt(q·s)) additional internal nodes.
-/

namespace IntervalSums.Anchor
open Finset

/-- At each level the retained internal cells use disjoint groups of marks.
Only their multiplicities matter. Here A is D^4 and the width at extra
depth j is g / (q·2^j). -/
structure SplitLevel (q s D j t : ℕ) : Prop where
  selected : t ≤ s
  groups : ∃ marks : Fin t → ℕ, (∑ i, marks i) ≤ q ∧
    ∀ i, D ^ 4 < marks i ∧ 2 ^ j < marks i ^ (D-1)

variable {q s D j t m b : ℕ}

theorem SplitLevel.decay (h : SplitLevel q s D j t) :
    D * 2 ^ (j / (4 * D)) * t ≤ Nat.sqrt (q * s) := by
  let l := j / (4 * D)
  obtain ⟨marks, hsum, hg⟩ := h.groups
  have hc : D ^ 4 * t ≤ q := by
    calc
      _ = ∑ _ : Fin t, D ^ 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ i, marks i := sum_le_sum fun i _ => (hg i).1.le
      _ ≤ _ := hsum
  have hd : (2 ^ l) ^ 4 * t ≤ q := by
    calc
      _ = ∑ _ : Fin t, (2 ^ l) ^ 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ i, marks i := by
        apply sum_le_sum
        intro i _
        by_contra! hlt
        have hle := Nat.pow_le_pow_left hlt.le (D-1)
        rw [← pow_mul, ← pow_mul] at hle
        have hj : l * 4 * (D-1) ≤ j := by
          calc
            _ ≤ l * 4 * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = 4 * D * (j / (4 * D)) := by unfold l; ring
            _ ≤ _ := Nat.mul_div_le _ _
        exact (hg i).2.not_ge (hle.trans (Nat.pow_le_pow_right (by decide) (by rwa [← Nat.mul_assoc])))
      _ ≤ _ := hsum
  apply Nat.le_sqrt.mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (D ^ 4 * t) * ((2 ^ l) ^ 4 * t) * (t * t) := by change (_ * (D * 2^l * t))^2 = _; unfold l; ring
    _ ≤ q * q * (s * s) := Nat.mul_le_mul (Nat.mul_le_mul hc hd)
      (Nat.mul_le_mul h.selected h.selected)
    _ = _ := by ring

private theorem initial_block (hD : 0 < D) (v : ℕ → ℕ) {B M : ℕ} (hm : M ≤ 4 * D)
    (h : ∀ i < M, D * 2 ^ (i / (4 * D)) * v i ≤ B) :
    ∑ i ∈ range M, v i ≤ 4 * B := by
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ range M, B := by
      apply sum_le_sum
      intro i hi
      have hh := h i (mem_range.mp hi)
      rwa [Nat.div_eq_of_lt ((mem_range.mp hi).trans_le hm), pow_zero, mul_one] at hh
    _ = M * B := by simp
    _ ≤ 4 * D * B := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

private theorem block_sum (hD : 0 < D) (M B : ℕ) (v : ℕ → ℕ)
    (h : ∀ i < M, D * 2 ^ (i / (4 * D)) * v i ≤ B) :
    ∑ i ∈ range M, v i ≤ 8 * B := by
  induction M using Nat.strong_induction_on generalizing v B with
  | ind M ih =>
    by_cases hm : M ≤ 4 * D
    · exact (initial_block hD v hm h).trans (by omega)
    have h₁ := initial_block (B := B) hD v (le_refl (4 * D))
      (fun i hi => h i (by omega))
    have h₂ : ∑ i ∈ range (M - 4 * D), v (4 * D + i) ≤ 8 * (B / 2) := by
      apply ih (M - 4 * D) (by omega) (B / 2) (fun i => v (4 * D + i))
      intro i hi
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have hh := h (4 * D + i) (by omega)
      rw [show (4 * D + i) / (4 * D) = i / (4 * D) + 1 by
        rw [Nat.add_comm]; exact Nat.add_div_right _ (by omega), pow_succ] at hh
      exact le_trans (le_of_eq (by ring)) hh
    conv_lhs => rw [show M = 4 * D + (M - 4 * D) by omega, sum_range_add]
    omega

theorem deep_levels (hD : 0 < D) (M : ℕ) (v : ℕ → ℕ)
    (h : ∀ i < M, SplitLevel q s D i (v i)) :
    ∑ i ∈ range M, v i ≤ 8 * Nat.sqrt (q * s) :=
  block_sum hD M _ v fun i hi => (h i hi).decay

private theorem first_powers (n : ℕ) : ∑ i ∈ range n, 2^(i+1) ≤ 2 * 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem early_levels (hs : 0 < s) (hb : 2 ^ m ≤ s * 2 ^ b) (v : ℕ → ℕ)
    (h : ∀ i < m, v i ≤ 2 ^ (i+1) ∧ v i ≤ s) :
    ∑ i ∈ range m, v i ≤ s * (b+2) := by
  have hr : 2 ^ (m-b) ≤ s := by
    by_cases hm : b ≤ m
    · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
      rwa [← pow_add, Nat.sub_add_cancel hm]
    · rwa [Nat.sub_eq_zero_of_le (by omega : m ≤ b), pow_zero]
  let r := m-b
  have h₁ : ∑ i ∈ range r, v i ≤ 2 * s := by
    refine le_trans (sum_le_sum ?_) ((first_powers r).trans (Nat.mul_le_mul_left _ hr))
    exact fun i hi => (h i ((mem_range.mp hi).trans_le (Nat.sub_le _ _))).1
  have h₂ : ∑ i ∈ range (m-r), v (r+i) ≤ b * s := by
    refine le_trans (sum_le_sum (g := fun _ => s) ?_) ?_
    · exact fun i hi => (h _ (by have := mem_range.mp hi; unfold r at *; omega)).2
    · simp
      exact Nat.mul_le_mul_right _ (by unfold r; omega)
  conv_lhs => rw [show m = r + (m-r) by unfold r; omega, sum_range_add]
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

def nodeBound (q s b : ℕ) := s * (b+2) + 8 * Nat.sqrt (q * s)

/-- Bounds for all internal levels, allowing any finite tail length. -/
theorem prune_bound (hs : 0 < s) (hD : 0 < D) (hb : 2 ^ m ≤ s * 2 ^ b)
    (M : ℕ) (v : ℕ → ℕ)
    (hi : ∀ i < m, v i ≤ 2 ^ (i+1) ∧ v i ≤ s)
    (hd : ∀ j < M, SplitLevel (2^m) s D j (v (m+j))) :
    ∑ i ∈ range (m+M), v i ≤ nodeBound (2^m) s b := by
  rw [sum_range_add]
  exact Nat.add_le_add (early_levels hs hb v hi)
    (deep_levels hD M (fun j => v (m+j)) hd)

end IntervalSums.Anchor
