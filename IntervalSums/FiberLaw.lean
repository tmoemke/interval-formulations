/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TestLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing over the visible descriptors

A request first exposes a partial description and then runs comparison
walks that can depend on that description. Keep the masses of both
stages together. The descriptor law on a larger request only has to
satisfy the deletion equation over the extensions of each smaller
descriptor. This suffices even for observations of the descriptor and
the replies jointly. No full subdivision has to be sampled.
-/
namespace IntervalSums.Flow.FiberLaw
open Finset Classical
noncomputable section

variable {P X : Type} {D : Finset P → Type} [∀ K, Fintype (D K)]
    (s : ℕ) (π : ∀ {K J : Finset P}, K ⊆ J → D J → D K)
    (L : ∀ K, D K → Law (P → X))

/-- Keep each partial descriptor as part of the outcome. -/
def jointLaw (K : Finset P) : Law (D K × (P → X)) where
  Ω := Σ a : D K, (L K a).Ω
  finite := inferInstance
  weight i := (L K i.1).weight i.2
  nonneg i := (L K i.1).nonneg i.2
  draw i := (i.1,(L K i.1).draw i.2)

theorem joint_avg (K : Finset P) (f : D K × (P → X) → ℝ) :
    (jointLaw L K).avg f = ∑ a, (L K a).avg (fun x => f (a,x)) := by
  simp only [jointLaw,Law.avg,Fintype.sum_sigma]

/-- Forget which descriptor led to the replies. -/
def μ (K : Finset P) : Law (P → X) := (jointLaw L K).map Prod.snd

theorem avg (K : Finset P) (f : (P → X) → ℝ) :
    (μ L K).avg f = ∑ a, (L K a).avg f :=
  joint_avg L K (fun z => f z.2)

theorem supports (K : Finset P) {pred : (P → X) → Prop}
    (h : ∀ a, (L K a).Supports pred) : (μ L K).Supports pred := by
  intro i hi
  exact h i.1 i.2 hi

/-- Only the original unnormalized masses enter this hypothesis.
There need not be a law on all pivots at once. -/
def Deletes : Prop :=
  ∀ {K J : Finset P} (sub : K ⊆ J), J.card ≤ s →
    ∀ (a : D K) (f : (P → X) → ℝ),
      (∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) →
      (∑ b with π sub b = a, (L J b).avg f) = (L K a).avg f

variable {s π L} {K J : Finset P}

/-- Restriction holds jointly for the descriptor and any observation
of the replies on the smaller request. -/
theorem joint (h : Deletes s π L) (sub : K ⊆ J) (cap : J.card ≤ s)
    (f : D K × (P → X) → ℝ)
    (hf : ∀ a x y, (∀ p ∈ K, x p = y p) → f (a,x) = f (a,y)) :
    (jointLaw L K).avg f = (jointLaw L J).avg (fun z => f (π sub z.1,z.2)) := by
  rw [joint_avg,joint_avg,← sum_fiberwise univ (π sub)]
  refine sum_congr rfl fun a _ => ?_
  rw [← h sub cap a _ (hf a)]
  refine sum_congr rfl fun b hb => ?_
  simp only [(mem_filter.mp hb).2]

theorem consistent (h : Deletes s π L) (sub : K ⊆ J) (cap : J.card ≤ s)
    (f : (P → X) → ℝ) (hf : ∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) :
    (μ L K).avg f = (μ L J).avg f :=
  joint h sub cap (fun z => f z.2) (fun _ => hf)

def sparseLaw (s : ℕ) (π : ∀ {K J : Finset P}, K ⊆ J → D J → D K)
    (L : ∀ K, D K → Law (P → X)) (h : Deletes s π L) : Labels.SparseLaw P X s where
  μ := μ L
  consistent := consistent h

/-- An event may depend on the descriptor and the visible replies. The
identity holds before normalization, including for events of mass zero. -/
theorem conditional {Y : Type} [DecidableEq Y] (h : Deletes s π L)
    (sub : K ⊆ J) (cap : J.card ≤ s) (obs : D K × (P → X) → Y)
    (ho : ∀ a x y, (∀ p ∈ K, x p = y p) → obs (a,x) = obs (a,y))
    (v : Y) (f : D K × (P → X) → ℝ)
    (hf : ∀ a x y, (∀ p ∈ K, x p = y p) → f (a,x) = f (a,y)) :
    (jointLaw L K).avg (fun z => if obs z = v then f z else 0) =
      (jointLaw L J).avg (fun z =>
        if obs (π sub z.1,z.2) = v then f (π sub z.1,z.2) else 0) := by
  apply joint h sub cap (fun z => if obs z = v then f z else 0)
  intro a x y he
  rw [ho a x y he,hf a x y he]

end
end IntervalSums.Flow.FiberLaw
