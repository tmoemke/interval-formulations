/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.WalkAllocation
public import IntervalSums.ListCode
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared walk budgets on a sparse set of pivots

All entries use the original pivot names. For the size bound alone,
pad the set of pivots with positive length to min(P,v) names, sort
the names, and list the lengths in the same order. Only these lengths
need a unary delimiter.
-/
namespace IntervalSums.Comparison.Batch.Budget
open Finset Classical
noncomputable section

def sparseShapes (P R v : ℕ) :=
  (Unary.shapes P R).filter fun l => (univ.filter fun i => 0 < l i).card ≤ v

def sparse (P R v h T : ℕ) : Finset (Entry P R T) :=
  (sparseShapes P R v).biUnion (block R h T)

variable {P R v h T b : ℕ}

theorem mem_sparseShapes {l : Fin P → ℕ} : l ∈ sparseShapes P R v ↔
    (∑ i, l i) ≤ R ∧ (univ.filter fun i => 0 < l i).card ≤ v := by
  rw [sparseShapes,mem_filter,Unary.mem_shapes]

private theorem padded (l : ↥(sparseShapes P R v)) :
    ∃ e : Fin (min P v) ↪o Fin P, ∀ i, 0 < l.val i → i ∈ Set.range e := by
  let s := univ.filter fun i => 0 < l.val i
  have hc : s.card ≤ P := by simpa using card_le_univ s
  have hv : s.card ≤ v := (mem_sparseShapes.mp l.property).2
  obtain ⟨t,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ s) (le_min hc hv)
    (by simp)
  refine ⟨t.orderEmbOfFin he,fun i hi => ?_⟩
  rw [range_orderEmbOfFin]
  exact ht (mem_filter.mpr ⟨mem_univ i,hi⟩)

private def names (l : ↥(sparseShapes P R v)) := (padded l).choose

private def code (l : ↥(sparseShapes P R v)) :
    ListCode.Lists (min P v) P × ↥(Unary.shapes (min P v) R) :=
  (⟨names l,(names l).monotone⟩,⟨fun i => l.val (names l i), by
    apply Unary.mem_shapes.mpr
    rw [← sum_image (f := l.val) (g := names l) (names l).injective.injOn]
    exact (sum_le_sum_of_subset (subset_univ _)).trans (mem_sparseShapes.mp l.property).1⟩)

private theorem code_injective : Function.Injective (code (P := P) (R := R) (v := v)) := by
  intro l m he
  have hn : ⇑(names l) = ⇑(names m) :=
    congrArg Subtype.val (congrArg Prod.fst he)
  have hl : (fun i => l.val (names l i)) = (fun i => m.val (names m i)) :=
    congrArg Subtype.val (congrArg Prod.snd he)
  rw [← hn] at hl
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ Set.range (names l)
  · obtain ⟨j,rfl⟩ := hi
    exact congrFun hl j
  · have hm : i ∉ Set.range (names m) := by rwa [← hn]
    have := mt ((padded l).choose_spec i) hi
    have := mt ((padded m).choose_spec i) hm
    omega

theorem sparseShapes_card (R : ℕ) (hp : P ≤ v * 2^b) :
    (sparseShapes P R v).card ≤ 2^(v*(b+3) + R) := by
  have he := Fintype.card_le_of_injective _ (code_injective (P := P) (R := R) (v := v))
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at he
  apply (he.trans (Nat.mul_le_mul (ListCode.card_le (min P v) hp)
    (Unary.shapes_card (min P v) R))).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left b (min_le_right P v)
  rw [Nat.mul_add, Nat.mul_comm v b]
  omega

theorem sparse_card (R h T : ℕ) (hp : P ≤ v * 2^b) :
    (sparse P R v h T).card ≤ 2^(v*(b+3) + R + (36*T+11) * R) := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun l hl =>
    block_card (mem_sparseShapes.mp hl).1 h T)).trans
  rw [smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (sparseShapes_card R hp)

theorem sparse_member (l : Fin P → ℕ) (hl : (∑ i, l i) ≤ R)
    (hv : (univ.filter fun i => 0 < l i).card ≤ v) (r : Entry P R T)
    (yes : ∀ i ∈ active R l, (fun u => r (i,u)) ∈ requests h T)
    (no : ∀ i ∉ active R l, ∀ u, r (i,u) = none) :
    r ∈ sparse P R v h T := by
  let c (i : ↥(active R l)) : ↥(requests h T) := ⟨_,yes i.val i.property⟩
  refine mem_biUnion.mpr ⟨l,mem_sparseShapes.mpr ⟨hl,hv⟩,mem_image.mpr ⟨c,mem_univ _,?_⟩⟩
  funext i
  by_cases hi : i.1 ∈ active R l
  · simp [assemble,hi,c]
  · simp [assemble,hi,no i.1 hi i.2]

end
end IntervalSums.Comparison.Batch.Budget
