/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedService
public import IntervalSums.ServiceHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 18 for the original service problem

The path includes all arc choices. A law on its feasible service subsets
keeps those coordinates, scales all service coordinates, and scales each
reward by the same factor. Composing with Theorem 17 uses the very same
formulation and the same penalized optimization problem.
-/

namespace IntervalSums.MixedService
open Finset Flow Service MixedTransfer CutCommonWord
noncomputable section

variable {V G I : Type} {n d : ℕ} {η : ℝ}

/-- The map Sη acts identically on the path coordinates. -/
def retain (η : ℝ) (z : Point (Exact G I n) I) : Point (Exact G I n) I :=
  (Sum.elim (fun d => z.1 (.inl d)) (fun i => (1-η) * z.1 (.inr i)),
    fun i => (1-η) * z.2 i)

private theorem linear_retain :
    IsLinearMap ℝ (retain (G := G) (I := I) (n := n) η) := by
  constructor
  · intro x y
    apply Prod.ext
    · funext i; cases i <;> simp [retain,mul_add]
    · funext i; simp [retain,mul_add]
  · intro c x
    apply Prod.ext
    · funext i; cases i <;> simp [retain]; ring
    · funext i; simp [retain]; ring

namespace Input
variable (X : Input V G I n)

private theorem lit_down (p : X.Path) (y z : I → Bool)
    (hy : X.Lit p y) (hle : z ≤ y) : X.Lit p z :=
  fun i hz => hy i (Bool.le_iff_imp.mp (hle i) hz)

private theorem le_capacity (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * X.u j) :
    ∀ j, 1 ≤ j → j ≤ n → d ≤ X.u j := by
  intro j hj hjn
  have hh : η * X.u j ≤ (X.u j : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg (X.u j) : (0:ℝ) ≤ _)
  exact_mod_cast (hd j hj hjn).trans hh

variable [Fintype I]

/-- First inclusion. This holds for arbitrary real factors, including
the two limiting cases, with no cardinality assumption on the path set. -/
theorem thin_hull (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * X.u j) :
    let P := X.problem d
    retain η '' P.hull P.outer ⊆ P.hull P.inner := by
  intro P
  rw [Set.image_subset_iff]
  apply convexHull_min _ ((convex_convexHull ℝ _).is_linear_preimage linear_retain)
  rintro _ ⟨⟨y,hy⟩,rfl⟩
  let M := Law.pure y
  have hm : M.Normal := by simp [M,Law.Normal]
  have hs : M.Supports P.outer := fun _ _ => hy
  obtain ⟨L,hn,hs',he,hr⟩ :=
    thin_law (fun i => (X.hab i).le) X.hbn hη hη' hd X.lit_down M hm hs
  have hl : L.Supports P.inner := fun w hw =>
    ⟨(hs' w hw).1,(hs' w hw).2,X.le_capacity hη' hd⟩
  have hu := mean_mem L hn hl P.exact P.reward
  change retain η (P.exact y,P.reward y) ∈ P.hull P.inner
  suffices hh : retain η (P.exact y,P.reward y) =
      ((fun d => L.avg (fun z => P.exact z d)),(fun i => L.avg (fun z => P.reward z i))) by
    rw [hh]
    exact hu
  apply Prod.ext
  · funext j
    cases j with
    | inl t =>
      simpa only [M, Law.pure_avg] using! (he (fun p => X.coord p t)).symm
    | inr i =>
      simpa only [M, Law.pure_avg, mul_one] using! (hr i (fun _ => 1)).symm
  · funext i
    simpa only [M, Law.pure_avg] using! (hr i (fun p => X.gain p i)).symm

/-- Some inner solution on the same path retains the required fraction
of any fixed objective. -/
theorem thin_objective (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * X.u j)
    (μ : I → ℝ) (y : X.Path × (I → Bool)) (hy : (X.problem d).outer y) :
    ∃ z, (X.problem d).inner (y.1,z) ∧
      (1-η) * MixedTransfer.objective (X.problem d) μ y ≤ MixedTransfer.objective (X.problem d) μ (y.1,z) := by
  obtain ⟨z,hzy,hf,hval⟩ := thin_reward (fun i => (X.hab i).le) X.hbn hy.2
    hη hη' hd (fun i => μ i * X.gain y.1 i)
  refine ⟨z,⟨X.lit_down y.1 y.2 z hy.1 hzy,hf,X.le_capacity hη' hd⟩,?_⟩
  simpa only [MixedTransfer.objective,problem,mul_left_comm] using hval

variable {S T A : Type} {Γ : Grammar S T A} {O : Output T (Exact G I n) I}
    {μ : I → ℝ} {ε : ℝ} {p : Mixed.Exponent} {q : ℕ}

/-- The LP part of Corollary 18, including the original inner and outer
guarantees. The only LP used is the one attached to the supplied recursion. -/
theorem service_formulation [Fintype G] [Nonempty I] [Fintype S] [Fintype T] [DecidableEq S]
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * X.u j)
    (h : Realizes (X.problem d) O Γ μ ε q)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) (hp : admissible p q) :
    let P := X.problem d
    let R := projected O Γ (budget ε q)
    (retain η '' P.hull P.outer ⊆ P.hull P.inner) ∧
      Mixed.Covers id μ p ε (P.hull P.inner) R ∧
      Mixed.Covers id μ p ε R (P.hull P.outer) := by
  classical
  exact ⟨X.thin_hull hη hη' hd,h.formulation hμ hs hε hp⟩

/-- The optimization part of Corollary 18. The conclusion compares a
maximizing derivation with *every* solution at the original capacities. -/
theorem service_best (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * X.u j)
    (h : Realizes (X.problem d) O Γ μ ε 1)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (w : Grammar.Result T A) (hw : Valid Γ w)
    (best : ∀ z, Valid Γ z → Grammar.total (penalized O μ) z ≤ Grammar.total (penalized O μ) w) :
    let P := X.problem d
    ∃ y fail, P.outer y ∧ Reads P O μ ε 1 w y fail ∧
      ∀ z, P.outer z →
        (1-η) * MixedTransfer.objective P μ z - ε ≤ MixedTransfer.objective P μ y := by
  obtain ⟨y,f,hy,hr,hb⟩ := h.best hμ hs hε w hw best
  refine ⟨y,f,hy,hr,?_⟩
  intro z hz
  obtain ⟨r,hz',hobj⟩ := X.thin_objective hη hη' hd μ z hz
  exact (sub_le_sub hobj (le_refl ε)).trans (hb _ hz')

end Input
end
end IntervalSums.MixedService
