/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveBatch
public import IntervalSums.Unary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared budgets for named pivot searches

A walk has a stable name (pivot, comparison number). Each execution uses
a prefix of each pivot's walks. The lengths can depend on previous answers.
For each vector of lengths we keep all subrequests, including those that
leave holes inside a prefix. A code is charged only for a walk belonging
to one of these prefixes.
-/
namespace IntervalSums.Comparison.Batch.Budget
open Finset Adaptive Classical
noncomputable section

abbrev Name (P R : ℕ) := Fin P × Fin R
abbrev Entry (P R T : ℕ) := Record (Name P R × Slot T) (Probe T) Reply

variable {P R T : ℕ}

def active (R : ℕ) (l : Fin P → ℕ) : Finset (Name P R) :=
  univ.filter fun i => i.2.val < l i.1

theorem active_card (l : Fin P → ℕ) : (active R l).card ≤ ∑ j, l j := by
  rw [active,card_filter,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [← card_filter,← card_range (l i)]
  exact card_le_card_of_injOn Fin.val
    (by intro j hj; simpa using hj)
    (fun _ _ _ _ he => Fin.ext he)

def assemble (l : Fin P → ℕ) (h T : ℕ) (c : ↥(active R l) → ↥(requests h T)) :
    Entry P R T :=
  fun i => if hi : i.1 ∈ active R l then (c ⟨i.1,hi⟩).val i.2 else none

def block (R h T : ℕ) (l : Fin P → ℕ) : Finset (Entry P R T) :=
  univ.image (assemble (R := R) l h T)

def records (P R h T : ℕ) : Finset (Entry P R T) :=
  (Unary.shapes P R).biUnion (block R h T)

theorem block_card {l : Fin P → ℕ} (hl : (∑ i, l i) ≤ R) (h T : ℕ) :
    (block R h T l).card ≤ 2^((36*T+11) * R) := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,pow_mul]
  exact (Nat.pow_le_pow_left (requests_card h T) _).trans
    (Nat.pow_le_pow_right (by positivity) ((active_card l).trans hl))

theorem records_card (P R h T : ℕ) :
    (records P R h T).card ≤ 2^(P + R + (36*T+11) * R) := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun l hl => block_card (Unary.mem_shapes.mp hl) h T)).trans
  rw [smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Unary.shapes_card P R)

theorem member {h : ℕ} (l : Fin P → ℕ) (hl : (∑ i, l i) ≤ R) (r : Entry P R T)
    (yes : ∀ i ∈ active R l, (fun u => r (i,u)) ∈ requests h T)
    (no : ∀ i ∉ active R l, ∀ u, r (i,u) = none) :
    r ∈ records P R h T := by
  let c (i : ↥(active R l)) : ↥(requests h T) := ⟨_,yes i.val i.property⟩
  refine mem_biUnion.mpr ⟨l,Unary.mem_shapes.mpr hl,mem_image.mpr ⟨c,mem_univ _,?_⟩⟩
  funext i
  by_cases hi : i.1 ∈ active R l
  · simp [assemble,hi,c]
  · simp [assemble,hi,no i.1 hi i.2]

end
end IntervalSums.Comparison.Batch.Budget
