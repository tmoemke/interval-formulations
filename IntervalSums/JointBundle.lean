/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointTable
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous reads from a dependent finite family

Each source has its own code type and its own marks. Fix all other
coordinates when imposing a source's equations. The underlying joint
mass may be correlated. Consistency follows by enlarging one request at
a time and applying the equations to each section of the joint table.
-/
namespace IntervalSums.Labels.Multi.Joint
open Classical Finset Experiment
noncomputable section

variable {I : Type} {P C : I → Type}
    {V : ∀ i, Space (C i)} {R : ∀ i, Experiment (P i) (C i)}
    {w : (∀ i, C i) → ℝ}

abbrev Others (i : I) := {j : I // j ≠ i}

/-- Insert one source's code alongside the fixed codes of the other sources. -/
def put (D : I → Type) (i : I) (x : D i) (u : ∀ j : Others i, D j.val) : ∀ j, D j :=
  (Equiv.piSplitAt i D).symm (x,u)

theorem put_self (D : I → Type) (i : I) (x : D i) (u : ∀ j : Others i, D j.val) :
    put D i x u i = x := by simp [put]

theorem put_other (D : I → Type) (i : I) (x : D i) (u : ∀ j : Others i, D j.val)
    (j : I) (hj : j ≠ i) : put D i x u j = u ⟨j,hj⟩ := by simp [put,hj]

private theorem put_map {D E : I → Type} (i : I) (g : ∀ j, D j → E j)
    (x : D i) (u : ∀ j : Others i, D j.val) :
    (fun j => g j (put D i x u j)) = put E i (g i x) (fun j => g j.val (u j)) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [put_self,put_self]
  rw [put_other _ _ _ _ _ hj,put_other _ _ _ _ _ hj]

def bundle (V : ∀ i, Space (C i)) : Space (∀ i, C i) where
  carrier := {u | ∀ i y, (fun c => u (put C i c y)) ∈ V i}
  zero_mem' := fun i _ => (V i).zero_mem
  add_mem' := fun hu hv i y => (V i).add_mem (hu i y) (hv i y)
  smul_mem' := fun a _ hu i y => (V i).smul_mem a (hu i y)

theorem Feasible.slice (h : Feasible (bundle V) w) (i : I) (y : ∀ j : Others i, C j.val) :
    Feasible (V i) (fun c => w (put C i c y)) :=
  ⟨fun _ => h.nonneg _,h.eqs i y⟩

theorem Feasible.slice_at (h : Feasible (bundle V) w) (i : I) (x : ∀ i, C i) :
    Feasible (V i) (fun c => w (Function.update x i c)) := by
  have he (c : C i) : Function.update x i c = put C i c (fun j => x j.val) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [put_self,Function.update_self]
    rw [put_other _ _ _ _ _ hj,Function.update_of_ne hj]
  simp_rw [he]
  exact h.slice _ _

/-- The order on the disjoint union compares marks from the same source. -/
inductive Within (R : ∀ i, Experiment (P i) (C i)) : Sigma P → Sigma P → Prop where
  | source (i : I) (p q : P i) (h : (R i).ord p q) : Within R ⟨i,p⟩ ⟨i,q⟩

@[simp] theorem within_iff {i : I} {p q : P i} :
    Within R ⟨i,p⟩ ⟨i,q⟩ ↔ (R i).ord p q :=
  ⟨fun h => by cases h with | source _ _ _ e => exact e,Within.source i p q⟩

def fiber (K : Finset (Sigma P)) (i : I) : Finset (P i) :=
  K.preimage (Sigma.mk i) sigma_mk_injective.injOn

@[simp] theorem mem_fiber {K : Finset (Sigma P)} {i : I} {p : P i} :
    p ∈ fiber K i ↔ (⟨i,p⟩ : Sigma P) ∈ K :=
  mem_preimage

@[simp] theorem fiber_empty (i : I) : fiber (P := P) ∅ i = ∅ := by
  ext
  simp

theorem fiber_mono {K J : Finset (Sigma P)} (sub : K ⊆ J) (i : I) :
    fiber K i ⊆ fiber J i :=
  fun _ hp => mem_fiber.mpr (sub (mem_fiber.mp hp))

variable [Fintype I]

private theorem put_prod (i : I) (x : ℝ) (u : Others i → ℝ) :
    (∏ j, put (fun _ => ℝ) i x u j) = x * ∏ j, u j := by
  rw [← mul_prod_erase _ _ (mem_univ i),put_self]
  congr 1
  rw [prod_subtype (p := fun j => j ≠ i) _ (by simp)]
  exact prod_congr rfl fun j _ => put_other _ _ _ _ _ j.property

/-- A deterministic or independent collection supplies a feasible joint table.
The converse will use only feasibility of the sections. -/
theorem Feasible.bundle_prod (v : ∀ i, C i → ℝ) (h : ∀ i, Feasible (V i) (v i)) :
    Feasible (bundle V) (fun c => ∏ i, v i (c i)) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (h i).nonneg _,fun i u => ?_⟩
  have he : (fun c => ∏ j, v j (put C i c u j)) =
      (∏ j : Others i, v j.val (u j)) • v i := by
    funext c
    rw [put_map i v,put_prod,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact (V i).smul_mem _ (h i).eqs

def bundleRead (R : ∀ i, Experiment (P i) (C i)) : Experiment (Sigma P) (∀ i, C i) where
  ord := Within R
  allows K := ∀ i, (R i).allows (fiber K i)
  Ω K := ∀ i, (R i).Ω (fiber K i)
  finite _ := inferInstance
  code K z i := (R i).code (fiber K i) (z i)
  factor K z := ∏ i, (R i).factor (fiber K i) (z i)
  pos _ _ := prod_nonneg fun i _ => (R i).pos _ _
  value K z p := (R p.1).value (fiber K p.1) (z p.1) p.2

private def evaluate (R : ∀ i, Experiment (P i) (C i)) (w : (∀ i, C i) → ℝ)
    (K : ∀ i, Finset (P i)) (f : (Sigma P → ℝ) → ℝ) :=
  ∑ z : ∀ i, (R i).Ω (K i),
    w (fun i => (R i).code (K i) (z i)) * (∏ i, (R i).factor (K i) (z i)) *
      f (Sigma.uncurry (fun i => (R i).value (K i) (z i)))

private def bySource (R : ∀ i, Experiment (P i) (C i)) (w : (∀ i, C i) → ℝ)
    (i : I) (L : Finset (P i)) (K : ∀ j : Others i, Finset (P j.val))
    (f : (Sigma P → ℝ) → ℝ) :=
  ∑ u : ∀ j : Others i, (R j.val).Ω (K j),
    (R i).mean (fun c => w (put C i c (fun j => (R j.val).code (K j) (u j)))) L
      (fun x => f (Sigma.uncurry (put (fun j => P j → ℝ) i x
        (fun j => (R j.val).value (K j) (u j))))) *
      ∏ j : Others i, (R j.val).factor (K j) (u j)

private theorem separate (R : ∀ i, Experiment (P i) (C i)) (w : (∀ i, C i) → ℝ)
    (i : I) (K : ∀ i, Finset (P i)) (f : (Sigma P → ℝ) → ℝ) :
    evaluate R w K f = bySource R w i (K i) (fun j => K j.val) f := by
  let D := fun j => (R j).Ω (K j)
  unfold evaluate bySource
  rw [← Equiv.sum_comp (Equiv.piSplitAt i D).symm,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mean,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  change w (fun j => (R j).code (K j) (put D i z u j)) *
    (∏ j, (R j).factor (K j) (put D i z u j)) *
    f (Sigma.uncurry (fun j => (R j).value (K j) (put D i z u j))) = _
  rw [put_map i (fun j => (R j).code (K j)),put_map i (fun j => (R j).factor (K j)),
    put_map i (fun j => (R j).value (K j)),put_prod]
  ring

private theorem enlarge (h : ∀ i, Reads (V i) (R i)) (hw : Feasible (bundle V) w)
    {K J : Finset (Sigma P)} (sub : K ⊆ J)
    (hk : (bundleRead R).allows K) (hj : (bundleRead R).allows J)
    (f : (Sigma P → ℝ) → ℝ) (hf : ∀ x y, (∀ p ∈ K, x p = y p) → f x = f y)
    (i : I) (L : ∀ j : Others i, Finset (P j.val)) :
    bySource R w i (fiber K i) L f = bySource R w i (fiber J i) L f := by
  refine sum_congr rfl fun u _ => congrArg (· * _) ?_
  apply (h i _ (hw.slice i _)).consistent (fiber_mono sub i) (hk i) (hj i)
  intro x y he
  apply hf
  rintro ⟨j,p⟩ hp
  by_cases e : j = i
  · subst j
    simp only [Sigma.uncurry,put_self]
    exact he p (mem_fiber.mpr hp)
  simp only [Sigma.uncurry,put_other _ _ _ _ _ e]

/-- Every section of the joint table obeys the corresponding local identities.
Enlarge the request in any order, with no change to the expectation of an
observable supported on the original marks. -/
theorem Reads.bundle (h : ∀ i, Reads (V i) (R i)) :
    Reads (Joint.bundle V) (bundleRead R) := by
  intro w hw
  refine ⟨hw.nonneg,?_,?_⟩
  · intro K J sub hk hj f hf
    let M (s : Finset I) (i : I) := if i ∈ s then fiber J i else fiber K i
    have main (s : Finset I) : evaluate R w (fiber K) f = evaluate R w (M s) f := by
      induction s using Finset.induction_on with
      | empty => simp [M]
      | @insert i s hi ih =>
        rw [ih,separate R w i (M s),separate R w i (M (insert i s))]
        have he : (fun j : Others i => M (insert i s) j.val) =
            (fun j : Others i => M s j.val) := by
          funext j
          simp [M,j.property]
        rw [he,show M s i = fiber K i from if_neg hi,
          show M (insert i s) i = fiber J i from if_pos (mem_insert_self _ _)]
        exact enlarge h hw sub hk hj f hf i _
    change evaluate R w (fiber K) f = evaluate R w (fiber J) f
    simpa [M] using main univ
  intro K hk z hz p hp q hq ho
  cases ho with
  | source i p q e =>
    let c (j : I) := (R j).code (fiber K j) (z j)
    let t (j : I) := (R j).factor (fiber K j) (z j)
    change 0 < w c * ∏ j, t j at hz
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc] at hz
    have hs := pos_of_mul_pos_left hz (prod_nonneg fun j _ => (R j).pos _ _)
    have he : put C i (c i) (fun j => c j.val) = c :=
      (Equiv.piSplitAt i C).symm_apply_apply c
    refine (h i _ (hw.slice i (fun j => c j.val))).ordered _ (hk i) (z i)
      ?_ p (mem_fiber.mpr hp) q (mem_fiber.mpr hq) e
    change 0 < w (put C i (c i) (fun j => c j.val)) * t i
    rwa [he]

/-- For a product witness, expectations of product observables factor. -/
theorem bundleRead_prod (R : ∀ i, Experiment (P i) (C i)) (v : ∀ i, C i → ℝ)
    (K : Finset (Sigma P)) (f : ∀ i, (P i → ℝ) → ℝ) :
    (bundleRead R).mean (fun c => ∏ i, v i (c i)) K
      (fun x => ∏ i, f i (fun p => x ⟨i,p⟩)) =
    ∏ i, (R i).mean (v i) (fiber K i) (f i) := by
  simp only [mean,bundleRead]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_mul_distrib]

theorem bundleRead_total (R : ∀ i, Experiment (P i) (C i)) (v : ∀ i, C i → ℝ) :
    (bundleRead R).mean (fun c => ∏ i, v i (c i)) ∅ (fun _ => 1) =
    ∏ i, (R i).mean (v i) ∅ (fun _ => 1) := by
  simpa using bundleRead_prod R v ∅ (fun _ _ => 1)

end
end IntervalSums.Labels.Multi.Joint
