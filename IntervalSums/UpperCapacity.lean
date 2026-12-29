/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From list capacities to the cubic request hypotheses

One grid uses the incoming list and two child lists. We overestimate
a terminal node by retaining the child allowance. All integer divisions
round down, so these bounds also work for smaller active depths.
-/

namespace IntervalSums.Upper
open Finset
noncomputable section

def slots (q t l : ℕ) := 2 * (q / 2^t) * (2^l)^2 * (t+1)^4 * (l+1)^4

def capacity (q t l : ℕ) := 2 * (slots q t l + 2 * slots q (t+1) l)

theorem slots_growth (q t l : ℕ) : slots q (t+1) l ≤ 8 * slots q t l := by
  have h : q / 2^(t+1) * 2 ≤ q / 2^t := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have ht := Nat.pow_le_pow_left (show t+1+1 ≤ 2*(t+1) by omega) 4
  unfold slots
  calc
    _ ≤ 2 * (q / 2^(t+1)) * (2^l)^2 * (2*(t+1))^4 * (l+1)^4 := by gcongr
    _ = 8 * (2 * (q / 2^(t+1) * 2) * (2^l)^2 * (t+1)^4 * (l+1)^4) := by ring
    _ ≤ _ := by gcongr

theorem capacity_le (q t l : ℕ) :
    capacity q t l ≤ 68 * (q / 2^t) * (2^l)^2 * (t+1)^4 * (l+1)^4 := by
  have he := slots_growth q t l
  unfold capacity
  apply le_trans (b := 34 * slots q t l) (by omega)
  unfold slots
  exact le_of_eq (by ring)

variable {s q r : ℕ}

theorem count_le (i : ℕ) (h : s ≤ q / 2^i) : (s:ℝ) ≤ q / (2:ℝ)^i := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mp h

theorem retain_fraction (t l : ℕ) (hq : q ≤ r) (hu : s ≤ q / 2^l)
    (hc : s ≤ capacity q t l) : (s:ℝ) ≤ r * fraction 68 t l := by
  rw [fraction,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · rw [← mul_div_assoc,mul_one]
    exact count_le _ (hu.trans (Nat.div_le_div_right hq))
  have hs : (s:ℝ) ≤ 68 * ((q / 2^t : ℕ) : ℝ) * ((2:ℝ)^l)^2 *
      ((t:ℝ)+1)^4 * ((l:ℝ)+1)^4 := by exact_mod_cast hc.trans (capacity_le q t l)
  have he := count_le t (show q / 2^t ≤ r / 2^t from Nat.div_le_div_right hq)
  calc
    _ ≤ _ := hs
    _ ≤ 68 * (r / (2:ℝ)^t) * ((2:ℝ)^l)^2 * ((t:ℝ)+1)^4 * ((l:ℝ)+1)^4 := by gcongr
    _ = _ := by ring

/-- Input data for one source occurrence. The number of active searches
and sum of excess lengths at a pivot depth are in `Anchor.Search.Level`. -/
structure Allocation (m : ℕ) where
  selected : ℕ
  within : selected ≤ 2^m
  retained : ℕ
  ancestors : retained ≤ selected * (m - Nat.log 2 selected + 2)
  searches : ∀ i : ℕ, Anchor.Search.Level (2^m) (min (2^i) selected)

namespace Allocation

variable {m : ℕ} (x : Allocation m)

def bits (P k : ℕ) :=
  if x.selected = 0 then 0 else
    request P k m x.retained (m - Nat.log 2 x.selected) (∑ i ∈ range m, (x.searches i).cost)

def price : ℝ := 64 * (38+60000)

theorem cubic_bits (P k : ℕ) :
    (x.bits P k : ℝ)^3 ≤ (unitCost P k price)^3 * x.selected * ((2:ℝ)^m)^2 := by
  by_cases hs : x.selected = 0
  · simp [bits,hs]
  have hr := Anchor.Search.ratio_index (Nat.pos_of_ne_zero hs) x.within
  rw [bits,if_neg hs]
  exact cubic P k hr.2 x.ancestors _
    (Anchor.Search.comparison_count (Nat.pos_of_ne_zero hs) hr.1 x.searches)

theorem full_bits (P k : ℕ) : (x.bits P k : ℝ) ≤ unitCost P k price * (2:ℝ)^m := by
  have hu : 0 ≤ unitCost P k price := by unfold unitCost price; positivity
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have hs : (x.selected:ℝ) ≤ 2^m := by exact_mod_cast x.within
  apply (x.cubic_bits P k).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (unitCost P k price)^3)) (by positivity : 0 ≤ ((2:ℝ)^m)^2)).trans_eq (by ring)

end Allocation

/-- Actual lists and their direct combinatorial capacity constraints. -/
structure AllocationFamily (m : ℕ) where
  up : ∀ k, Fin (1+k) → Allocation (m-k/2)
  verify : ∀ k, ℕ → Allocation (m-k/2)
  narrow : ∀ k i, (verify k i).selected ≤ Full.resolution m k / 2^i
  grid : ∀ k, ℕ → ℕ → Allocation (m-k/2)
  common : ℕ → ℕ → ℕ → ℕ
  coarser : ∀ k t l, common k t l ≤ Full.resolution m k
  multiples : ∀ k t l, (grid k t l).selected ≤ common k t l / 2^l
  active : ∀ k t l, (grid k t l).selected ≤ capacity (common k t l) t l

def AllocationFamily.tables {m : ℕ} (F : AllocationFamily m) (P : ℕ) :
    Tables P m Allocation.price 68 where
  up k := ∑ i, ((F.up k i).bits P k : ℝ)
  verify k i := ((F.verify k i).bits P k : ℝ)
  grid k t l := ((F.grid k t l).bits P k : ℝ)
  up_le k _ := by
    apply (sum_le_sum (s := univ) (fun i _ => (F.up k i).full_bits P k)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Full.resolution]
    push_cast
    exact le_of_eq (by ring)
  verify_nonneg _ _ := Nat.cast_nonneg _
  grid_nonneg _ _ _ := Nat.cast_nonneg _
  verify_le k _ i _ := by
    have hu : 0 ≤ unitCost P k Allocation.price := by unfold unitCost Allocation.price; positivity
    apply ((F.verify k i).cubic_bits P k).trans
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat]
    have he := count_le i (F.narrow k i)
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat] at he
    gcongr
  grid_le k _ t _ l _ := by
    have hu : 0 ≤ unitCost P k Allocation.price := by unfold unitCost Allocation.price; positivity
    apply ((F.grid k t l).cubic_bits P k).trans
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat]
    have he := retain_fraction t l (F.coarser k t l) (F.multiples k t l) (F.active k t l)
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat] at he
    gcongr

end
end IntervalSums.Upper
