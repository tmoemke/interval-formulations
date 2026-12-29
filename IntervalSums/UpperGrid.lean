/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperParameters
public import IntervalSums.ListBudget
public import IntervalSums.AnchorSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing the cost of the local tables

Use a rational geometric majorant with ratio 31/32. Its twelfth power
is at least one half. This lets the cubic budget for a pruned request
combine directly with the two bounds on the retained fraction.
-/

namespace IntervalSums.Upper
open Finset Lower Mixed
noncomputable section

def ρ : ℝ := 31/32
def decay (i : ℕ) := ((i:ℝ)+1) * ρ^i

theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem decay_nonneg (i) : 0 ≤ decay i := by unfold decay ρ; positivity

theorem decay_sum (L : ℕ) : ∑ i ∈ range L, decay i ≤ 1024 := by
  let tail (i : ℕ) := (32 * i + 1024 : ℝ) * ρ^i
  have he (i) : tail i = decay i + tail (i+1) := by
    unfold tail decay
    rw [pow_succ]
    push_cast
    unfold ρ
    ring
  have hs : (∑ i ∈ range L, decay i) + tail L = 1024 := by
    induction L with
    | zero => simp [tail]
    | succ i ih => rw [sum_range_succ,add_assoc,← he,ih]
  exact (le_add_of_nonneg_right (by unfold tail ρ; positivity)).trans_eq hs

theorem rho_bound (b : ℕ) (hb : b = 3 ∨ b = 12) (i : ℕ) :
    1 / (2:ℝ)^i ≤ (ρ^i)^b := by
  rw [← one_pow i (M := ℝ),← div_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by rcases hb with rfl|rfl <;> norm_num [ρ]) i

variable {c G q s w : ℝ}

theorem verify_cost (i : ℕ) (hc : 0 ≤ c) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (h : w^3 ≤ c^3 * s * q^2) (hi : s ≤ q / 2^i) :
    w ≤ c*q * decay i := by
  have hp := rho_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity : 0 ≤ ρ^i)
      (by simp : (1:ℝ) ≤ i+1)) (mul_nonneg hc hq))
  apply (pow_le_pow_iff_left₀ hw (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  calc
    _ ≤ c^3 * (q / 2^i) * q^2 := h.trans (by gcongr)
    _ = (c*q)^3 * (1 / 2^i) := by ring
    _ ≤ _ := by
      rw [mul_pow (c*q)]
      exact mul_le_mul_of_nonneg_left (rho_bound 3 (Or.inl rfl) i) (by positivity)

def fraction (G : ℝ) (t l : ℕ) :=
  min (1 / (2:ℝ)^l) (G * (2^l)^2 / 2^t * ((t:ℝ)+1)^4 * ((l:ℝ)+1)^4)

theorem fraction_nonneg (hG : 1 ≤ G) (t l : ℕ) : 0 ≤ fraction G t l := by
  unfold fraction
  positivity

theorem fraction_four (hG : 1 ≤ G) (t l : ℕ) :
    (fraction G t l)^4 ≤ (G * decay t * decay l)^12 := by
  have hn := fraction_nonneg hG t l
  let a := (t:ℝ)+1
  let b := (l:ℝ)+1
  have ha : 1 ≤ a := by simp [a]
  have hb : 1 ≤ b := by simp [b]
  have hu : fraction G t l ≤ 1 / (2:ℝ)^l := min_le_left ..
  have hv : fraction G t l ≤ G * ((2:ℝ)^l)^2 / 2^t * a^4 * b^4 := min_le_right ..
  calc
    _ = (fraction G t l)^3 * fraction G t l := by ring
    _ ≤ (1 / (2:ℝ)^l)^3 * (G * ((2:ℝ)^l)^2 / 2^t * a^4 * b^4) := by gcongr
    _ = G * a^4 * b^4 * (1 / 2^t) * (1 / 2^l) := by field_simp
    _ ≤ G^12 * a^12 * b^12 * (ρ^t)^12 * (ρ^l)^12 := by
      have := rho_pos
      exact mul_le_mul (mul_le_mul
        (mul_le_mul (mul_le_mul (le_self_pow₀ hG (by decide : (12:ℕ) ≠ 0))
          (pow_le_pow_right₀ ha (by decide)) (by positivity) (by positivity))
          (pow_le_pow_right₀ hb (by decide)) (by positivity) (by positivity))
        (rho_bound 12 (Or.inr rfl) t) (by positivity) (by positivity))
        (rho_bound 12 (Or.inr rfl) l) (by positivity) (by positivity)
    _ = _ := by unfold a b decay; ring

theorem grid_cost (t l : ℕ) (hc : 0 ≤ c) (hq : 0 ≤ q) (hw : 0 ≤ w) (hG : 1 ≤ G)
    (h : w^3 ≤ c^3 * s * q^2) (hs : s ≤ q * fraction G t l) :
    w ≤ c*q * (G * decay t * decay l) := by
  have hn := fraction_nonneg hG t l
  have ht := decay_nonneg t
  have hl := decay_nonneg l
  have he : fraction G t l ≤ (G * decay t * decay l)^3 := by
    apply (pow_le_pow_iff_left₀ hn (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul]
    exact fraction_four hG t l
  apply (pow_le_pow_iff_left₀ hw (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  calc
    _ ≤ c^3 * (q * fraction G t l) * q^2 := h.trans (by gcongr)
    _ = (c*q)^3 * fraction G t l := by ring
    _ ≤ _ := by rw [mul_pow (c*q)]; exact mul_le_mul_of_nonneg_left he (by positivity)

end
end IntervalSums.Upper
