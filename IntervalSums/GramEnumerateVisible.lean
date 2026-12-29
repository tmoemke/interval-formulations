/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateWalks
public import IntervalSums.GramEnumerateOrder
public import IntervalSums.ComparisonCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable sparse transcript alphabets

For each admitted walk vector only the active walks are expanded.
The final filter enforces the mask of retained pivots. The resulting
set is exactly the one used by the physical rows.
-/
namespace IntervalSums.Enumerate.Walks
open Finset Comparison Comparison.Batch Comparison.Pivot Comparison.Pivot.Band
  Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {P R v h T : ℕ}

def equality (P R T : ℕ) : DecidableEq (Budget.Entry P R T) :=
  fun x y => decidable_of_iff (∀ i, x i = y i) funext_iff.symm

def block (R h T : ℕ) (l : Fin P → ℕ) : Finset (Budget.Entry P R T) :=
  letI := equality P R T
  univ.image (Budget.assemble (R := R) l h T)

def sparse (P R v h T : ℕ) : Finset (Budget.Entry P R T) :=
  letI := equality P R T
  (shapes P R v).biUnion (block R h T)

theorem block_eq (R h T : ℕ) (l : Fin P → ℕ) :
    block R h T l = Budget.block R h T l := by
  classical
  ext x
  simp only [block,Budget.block,mem_image]

theorem sparse_eq (P R v h T : ℕ) : sparse P R v h T = Budget.sparse P R v h T := by
  classical
  ext x
  simp only [sparse,Budget.sparse,mem_biUnion,block_eq,shapes_eq]

theorem block_candidates {l : Fin P → ℕ} (hl : (∑ i, l i) ≤ R) (h T : ℕ) :
    Fintype.card (↥(Budget.active R l) → ↥(requests h T)) ≤ 2^((36*T+11) * R) := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,pow_mul]
  exact (Nat.pow_le_pow_left (requests_card h T) _).trans
    (Nat.pow_le_pow_right (by positivity) ((Budget.active_card l).trans hl))

theorem candidates {b : ℕ} (R h T : ℕ) (hp : P ≤ v*2^b) :
    (∑ l ∈ shapes P R v, Fintype.card (↥(Budget.active R l) → ↥(requests h T))) ≤
      2^(v*(b+3)+R+(36*T+11)*R) := by
  rw [shapes_eq]
  refine (sum_le_card_nsmul _ _ _ (fun l hl =>
    block_candidates (Budget.mem_sparseShapes.mp hl).1 h T)).trans ?_
  rw [smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Budget.sparseShapes_card R hp)

variable (x : Anchor.Search.Requests) (s b U : ℕ) (K : Finset (Fin x.size))

def restricted : Finset (Budget.Entry x.size (walks s b) (steps U)) :=
  (sparse x.size (walks s b) (picks s b) (Nat.clog 2 U) (steps U)).filter
    (fun r => ∀ j, j.1.1 ∉ retained x K → r j = none)

theorem restricted_eq : restricted x s b U K = visible x s b U K := by
  classical
  ext r
  simp only [restricted,visible,available,mem_filter,sparse_eq,retained_eq]
  simp [viewSlots]

def empty : Fintype (visible x 0 b U K) := by
  let r : Budget.Entry x.size (walks 0 b) (steps U) := fun _ => none
  have hr : r ∈ visible x 0 b U K := by
    simp only [visible, mem_filter]
    refine ⟨?_,fun _ _ => rfl⟩
    apply Budget.sparse_member (fun _ => 0) (by simp) (by simp)
    · intro i hi
      simp [Budget.active] at hi
    · intros
      rfl
  exact ⟨{⟨r,hr⟩},fun w => mem_singleton.mpr (Subtype.ext (funext fun i =>
    False.elim (by have := i.1.2.isLt; simp [walks] at this)))⟩

def alphabet : Fintype (visible x s b U K) :=
  if h : s = 0 then h.symm ▸ empty x b U K
  else restricted_eq x s b U K ▸ (inferInstance : Fintype (restricted x s b U K))

end IntervalSums.Enumerate.Walks
