/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FiberLaw
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deletion by partitioning the complete transcripts

Fix a smaller descriptor and partition the replies according to their
visible entries. In each class, the retained values can be read from
any extension. A descriptor with no extension has zero mass in every
class, so the argument needs neither positive masses nor surjectivity.
-/
namespace IntervalSums.Flow.FiberLaw
open Finset Classical
noncomputable section

variable {P X Y : Type} [Fintype Y] {D : Finset P → Type} [∀ K, Fintype (D K)]
    {s : ℕ} {π : ∀ {K J : Finset P}, K ⊆ J → D J → D K}

def outcomes (w : ∀ K, D K → Y → ℝ) (hw : ∀ K a z, 0 ≤ w K a z)
    (val : ∀ K, D K → Y → P → X) (K : Finset P) (a : D K) : Law (P → X) where
  Ω := Y
  finite := inferInstance
  weight := w K a
  nonneg := hw K a
  draw := val K a

private theorem byClass (e : Y → Y → Prop) (h : Equivalence e) (F G : Y → ℝ)
    (he : ∀ z, (∑ y with e z y, F y) = ∑ y with e z y, G y) :
    ∑ y, F y = ∑ y, G y := by
  let c (z : Y) := univ.filter (e z)
  have hc (z : Y) : univ.filter (fun y => c y = c z) = c z := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro hy
      rw [← hy]
      exact mem_filter.mpr ⟨mem_univ _,h.refl _⟩
    · intro hy
      have hy' := (mem_filter.mp hy).2
      ext a
      simp only [c,mem_filter,mem_univ,true_and]
      exact ⟨h.trans hy',h.trans (h.symm hy')⟩
  rw [← sum_fiberwise univ c,← sum_fiberwise univ c]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : ∃ z, c z = S
  · obtain ⟨z,rfl⟩ := hs
    rw [hc z]
    exact he z
  push Not at hs
  simp [hs]

variable {w : ∀ K, D K → Y → ℝ} {hw : ∀ K a z, 0 ≤ w K a z}
    {val : ∀ K, D K → Y → P → X}

theorem deletes_of_partition (agree : Finset P → Y → Y → Prop)
    (equiv : ∀ K, Equivalence (agree K))
    (mass : ∀ {K J : Finset P} (sub : K ⊆ J), J.card ≤ s → ∀ a z,
      (∑ b with π sub b = a, ∑ y with agree K z y, w J b y) =
        ∑ y with agree K z y, w K a y)
    (same : ∀ {K J : Finset P} (sub : K ⊆ J), J.card ≤ s →
      ∀ a b, π sub b = a → ∀ z y, agree K z y →
        ∀ i ∈ K, val J b y i = val K a z i) :
    Deletes s π (outcomes w hw val) := by
  intro K J sub cap a f hf
  let E := univ.filter (fun b => π sub b = a)
  change (∑ b ∈ E, ∑ y, w J b y * f (val J b y)) =
    ∑ y, w K a y * f (val K a y)
  rw [sum_comm]
  apply byClass (agree K) (equiv K)
  intro z
  let S := univ.filter (agree K z)
  have he : (∑ b ∈ E, ∑ y ∈ S, w J b y) = ∑ y ∈ S, w K a y := mass sub cap a z
  have hh (b) (hb : b ∈ E) (y) (hy : y ∈ S) :
      f (val J b y) = f (val K a z) :=
    hf _ _ (same sub cap a b (mem_filter.mp hb).2 z y (mem_filter.mp hy).2)
  rw [sum_comm]
  calc
    _ = ∑ b ∈ E, ∑ y ∈ S, w J b y * f (val K a z) :=
      sum_congr rfl fun b hb => sum_congr rfl fun y hy => by rw [hh b hb y hy]
    _ = ∑ y ∈ S, w K a y * f (val K a z) := by
      simp only [← sum_mul,he]
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      by_cases h : E.Nonempty
      · obtain ⟨b,hb⟩ := h
        rw [← hh b hb y hy]
        exact congrArg (w K a y * ·) (hf _ _
          (same sub cap a b (mem_filter.mp hb).2 y y ((equiv K).refl y)))
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
      have hz := (single_le_sum (f := w K a) (fun u _ => hw K a u) hy).trans he.ge
      rw [le_antisymm hz (hw K a y),zero_mul,zero_mul]

end
end IntervalSums.Flow.FiberLaw
