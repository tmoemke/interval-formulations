/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MultiLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a family of sparse laws from a table

The code of an outcome specifies one table entry. A nonnegative factor
can restrict the outcome to a given earlier observation. Multiple
experiments can share a joint table of entries.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical Comparison.Pivot
noncomputable section

structure Experiment (P C : Type) where
  ord : P → P → Prop
  allows : Finset P → Prop
  Ω : Finset P → Type
  finite : ∀ K, Fintype (Ω K)
  code : ∀ K, Ω K → C
  factor : ∀ K, Ω K → ℝ
  pos : ∀ K z, 0 ≤ factor K z
  value : ∀ K, Ω K → P → ℝ

attribute [instance] Experiment.finite

namespace Experiment
variable {P C : Type} (R : Experiment P C) (w : C → ℝ)

def mean (K : Finset P) (f : (P → ℝ) → ℝ) :=
  ∑ z, w (R.code K z) * R.factor K z * f (R.value K z)

structure Good : Prop where
  nonneg : ∀ c, 0 ≤ w c
  consistent : ∀ {K J : Finset P}, K ⊆ J → R.allows K → R.allows J → ∀ f : (P → ℝ) → ℝ,
    (∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) → R.mean w K f = R.mean w J f
  ordered : ∀ K, R.allows K → ∀ z, 0 < w (R.code K z) * R.factor K z →
    ∀ p ∈ K, ∀ r ∈ K, R.ord p r → R.value K z p ≤ R.value K z r

def family (h : R.Good w) : Family R.ord R.allows where
  μ K := ⟨R.Ω K,inferInstance,fun z => w (R.code K z) * R.factor K z,
    fun z => mul_nonneg (h.nonneg _) (R.pos K z),R.value K⟩
  consistent := h.consistent
  ordered := h.ordered

variable {S J : Type} [DecidableEq S] [Fintype J] {G : System S J} {i : S}

theorem balanced (M : J → C → ℝ) (h : ∀ j, R.Good (M j)) (K : Finset P)
    (hc : ∀ z, Conserved G i (fun j => M j (R.code K z))) :
    Balanced (fun j => R.family (M j) (h j)) G i K := by
  intro f _
  have he := combine (fun z j => M j (R.code K z)) (fun z => R.factor K z * f (R.value K z)) hc
  simp only [← mul_assoc] at he
  exact he

end Experiment
end
end IntervalSums.Labels.Multi
