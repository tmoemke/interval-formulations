/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperLocal
public import IntervalSums.UpperUniform

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification and target requests at one node

The number of entries at a grid is controlled by its two separate
capacity bounds. The summation is independent of every truncation
point, so the shorter physical depths are covered by padding with
zeros. Constant multiplicities may be incorporated in c.
-/

namespace IntervalSums.Upper
open Finset Mixed
noncomputable section

def unitCost (P k : ℕ) (c : ℝ) := c * (width P k + 1 : ℝ)

/-- The hypotheses on `verify` and `grid` are the output of the
pruned-code cubic estimate and the respective bounds on s/q. -/
structure Tables (P m : ℕ) (c G : ℝ) where
  up : ℕ → ℝ
  verify : ℕ → ℕ → ℝ
  grid : ℕ → ℕ → ℕ → ℝ
  up_le : ∀ k, k < Full.cap m →
    up k ≤ unitCost P k c * Full.resolution m k * (1+k)
  verify_nonneg : ∀ k i, 0 ≤ verify k i
  verify_le : ∀ k, k < Full.cap m → ∀ i, i ≤ m →
    let q := (Full.resolution m k : ℝ)
    (verify k i)^3 ≤ (unitCost P k c)^3 * (q / 2^i) * q^2
  grid_nonneg : ∀ k t l, 0 ≤ grid k t l
  grid_le : ∀ k, k < Full.cap m → ∀ t, t ≤ m → ∀ l, l ≤ m →
    let q := (Full.resolution m k : ℝ)
    (grid k t l)^3 ≤ (unitCost P k c)^3 * (q * fraction G t l) * q^2

namespace Tables

variable {P m : ℕ} {c G : ℝ} (B : Tables P m c G)

def atDistance (k : ℕ) :=
  B.up k + (∑ i ∈ range (m+1), B.verify k i) +
    ∑ t ∈ range (m+1), ∑ l ∈ range (m+1), B.grid k t l

def bits := ∑ k ∈ range (Full.cap m), B.atDistance k

theorem atDistance_bound (hc : 0 ≤ c) (hG : 1 ≤ G) {k : ℕ} (hk : k < Full.cap m) :
    B.atDistance k ≤ unitCost P k c * Full.resolution m k * (1100000 * G * (1+k)) := by
  let A := unitCost P k c * Full.resolution m k
  have hc' : 0 ≤ unitCost P k c := by unfold unitCost; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have hv : (∑ i ∈ range (m+1), B.verify k i) ≤ A * 1024 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (decay_sum (m+1)) ha)
    rw [mul_sum]
    exact sum_le_sum fun i hi => verify_cost i hc' (Nat.cast_nonneg _) (B.verify_nonneg _ _)
      (B.verify_le k hk i (Nat.le_of_lt_succ (mem_range.mp hi))) le_rfl
  have ht : (∑ t ∈ range (m+1), ∑ l ∈ range (m+1), B.grid k t l) ≤
      A * G * 1024 * 1024 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (decay_sum (m+1)) (by positivity : 0 ≤ A * G * 1024))
    rw [mul_sum]
    refine sum_le_sum fun t hit => ?_
    have hp := decay_nonneg t
    rw [mul_right_comm _ (1024:ℝ)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (decay_sum (m+1)) (by positivity : 0 ≤ A*G*decay t))
    rw [mul_sum]
    refine sum_le_sum fun l hil => ?_
    have he := grid_cost t l hc' (Nat.cast_nonneg _) (B.grid_nonneg k t l) hG
      (B.grid_le k hk t (Nat.le_of_lt_succ (mem_range.mp hit)) l
        (Nat.le_of_lt_succ (mem_range.mp hil))) le_rfl
    exact he.trans_eq (by unfold A; ring)
  apply (add_le_add (add_le_add (B.up_le k hk) hv) ht).trans
  change A * (1+k) + A * 1024 + A * G * 1024 * 1024 ≤ A * _
  have hx := mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) k)
  have he : (1+k:ℝ) + 1024 + G * 1024 * 1024 ≤ 1100000 * G * (1+k) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [mul_le_mul_of_nonneg_left he ha]

theorem distance_sum (m : ℕ) :
    (∑ k ∈ range (Full.cap m), (2:ℝ)^m / 2^(k/2) * (1 + (k:ℝ))^2) ≤ 104 * 2^m := by
  have h := ListBudget.sum_le (Full.cap m) 1 (by positivity : 0 ≤ (2:ℝ)^m)
  apply le_trans _ h
  refine sum_le_sum fun k _ => le_of_eq ?_
  simp
  ring

theorem total {p : Exponent} {n : ℕ} {Q : ℝ} (hQ : 0 < Q)
    (B : Tables (moment p n Q) m c G) (hc : 0 ≤ c) (hG : 1 ≤ G) :
    B.bits ≤ 572000000 * c * G * ((2:ℝ)^m * rate p n Q) := by
  let R := rate p n Q
  have hr : 1 ≤ R := rate_one p n hQ
  let C := 5500000 * c * G * R
  have hp : 0 ≤ C := by unfold C; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left (distance_sum m) hp).trans_eq
    (show C * (104 * 2^m) = _ by unfold C R; ring))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.mp hk
  apply (B.atDistance_bound hc hG hk').trans
  rw [unitCost,resolution_eq hk']
  have hl := width_rate p n k hQ
  calc
    _ ≤ c * (5 * rate p n Q * (1 + k)) * (2^m / 2^(k/2)) * (1100000 * G * (1+k)) := by gcongr
    _ = _ := by unfold C R; ring

end Tables
end
end IntervalSums.Upper
