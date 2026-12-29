/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing the list costs at one node

The sum in Section 3 counts the distance choices above a block and the
unresolved marks at every depth inside it. The two telescoping identities
below make the geometric decay explicit. The coefficient 104 bounds this
sum before any constants in the encoding of an individual list are applied.
-/

namespace IntervalSums.ListBudget

open Finset
noncomputable section

/-- The remaining cost of depths starting at `i` for one fixed distance. -/
private def innerTail (k i : ℕ) : ℝ := 2 * (2 + (k : ℝ) + i) / 2 ^ i

private theorem inner_step (k i : ℕ) :
    innerTail k i = (1 + (k : ℝ) + i) / 2 ^ i + innerTail k (i+1) := by
  unfold innerTail
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem depth_sum (k L : ℕ) :
    (∑ i ∈ range L, (1 + (k : ℝ) + i) / 2 ^ i) + 2 * (2 + (k : ℝ) + L) / 2 ^ L =
      2 * (2 + (k : ℝ)) := by
  change _ + innerTail k L = _
  induction L with
  | zero => simp [innerTail]
  | succ L ih =>
    rw [sum_range_succ, add_assoc, ← inner_step]
    exact ih

theorem depth_le (k L : ℕ) :
    (∑ i ∈ range L, (1 + (k : ℝ) + i) / 2 ^ i) ≤ 2 * (2 + (k : ℝ)) :=
  (le_add_of_nonneg_right (by positivity)).trans_eq (depth_sum k L)

/-- Replacing the sum over depths by its upper bound gives this summand. -/
private def term (k : ℕ) : ℝ :=
  ((k : ℝ) * (1 + k) + 2 * (2 + (k : ℝ))) / 2 ^ (k / 2)

/-- The remaining cost of distances starting at `2*j`. -/
private def outerTail (j : ℕ) : ℝ := (16 * (j : ℝ)^2 + 64 * j + 104) / 2 ^ j

private theorem outer_step (j : ℕ) :
    outerTail j = term (2*j) + term (2*j+1) + outerTail (j+1) := by
  unfold outerTail term
  rw [show 2*j/2 = j by omega, show (2*j+1)/2 = j by omega, pow_succ (2 : ℝ) j]
  push_cast
  field_simp
  ring

private theorem even_sum (J : ℕ) :
    (∑ k ∈ range (2*J), term k) + outerTail J = 104 := by
  induction J with
  | zero => norm_num [outerTail]
  | succ J ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc, add_assoc, ← add_assoc (term _),
      ← outer_step]
    exact ih

private theorem distance_le (K : ℕ) : (∑ k ∈ range K, term k) ≤ 104 := by
  calc
    _ ≤ ∑ k ∈ range (2*K), term k := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro k _ _
      unfold term
      positivity
    _ ≤ (∑ k ∈ range (2*K), term k) + outerTail K := by
      exact le_add_of_nonneg_right (by unfold outerTail; positivity)
    _ = _ := even_sum K

/-- Each distance may have its own cutoff, for example the last depth
with unresolved marks at that distance. -/
theorem sum_le_variable (K : ℕ) (L : ℕ → ℕ) {q₀ : ℝ} (hq : 0 ≤ q₀) :
    (∑ k ∈ range K, (q₀ / 2 ^ (k / 2)) *
      ((k : ℝ) * (1 + k) + ∑ i ∈ range (L k), (1 + (k : ℝ) + i) / 2 ^ i)) ≤
      104 * q₀ := by
  calc
    _ ≤ ∑ k ∈ range K, term k * q₀ := by
      apply sum_le_sum
      intro k _
      apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (depth_le k (L k)))
        (by positivity : 0 ≤ q₀ / 2 ^ (k / 2))).trans_eq
      unfold term
      ring
    _ = (∑ k ∈ range K, term k) * q₀ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (distance_le K) hq

/-- The list cost is linear in the initial resolution, independently
of both the distance cutoff and the depth cutoff. -/
theorem sum_le (K L : ℕ) {q₀ : ℝ} (hq : 0 ≤ q₀) :
    (∑ k ∈ range K, (q₀ / 2 ^ (k / 2)) *
      ((k : ℝ) * (1 + k) + ∑ i ∈ range L, (1 + (k : ℝ) + i) / 2 ^ i)) ≤
      104 * q₀ :=
  sum_le_variable K (fun _ => L) hq

end
end IntervalSums.ListBudget
