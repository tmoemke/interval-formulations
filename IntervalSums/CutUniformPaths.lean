/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutUniform
public import IntervalSums.CutFormulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform approximation on expanded paths

Keep the paths for which every individual counter test passes. The
position lists supply such an extension of every original path. Their
width is independent of the query weights, objective and norm.
-/

namespace IntervalSums.CutUniformPaths
open CutPaths CutCounters CutLists CutStrideLists Finset

variable {C I Y : Type} [Fintype C] {n h : ℕ}

/-- The exact position lists work simultaneously for all coordinates.
Only the choice of indices depends on the path. -/
theorem witnesses (lev : C → I → ℕ) (l : ℕ) (a b : I → ℕ)
    (hl : ∀ c i, lev c i ≤ h) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : StrictMono g) (hg0 : g 0 = 0) :
    let B := CutUniform.bits (g n) h (2^l)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      (∀ c j, ∀ z ∈ T c j, ∀ i, z.1 i ≤ 2^min (lev c i) l ∧ z.2 i ≤ 2^min (lev c i) l) ∧
      ∀ R : Y → C → ℕ → ℕ, (∀ y c, Nondecreasing (R y c)) → (∀ y c, R y c 0 = 0) →
      (∀ y c j, j < n → R y c (j+1) - R y c j ≤ g (j+1) - g j) →
      ∀ y, ∃ x : Expanded Y C n B, x.1 = y ∧ ∀ i, tests lev l a b R T x i = 0 := by
  intro B
  choose T hT using fun c => CutUniform.dyadic_lists (lev c) l a b (hl c) hab hbn g hg hg0
  have ht : ∀ c j, (T c j).length = 2^B := fun c => (hT c).1
  refine ⟨T,ht,fun c => (hT c).2.1,?_⟩
  intro R hr h0 hsize y
  choose z hz he using fun c => (hT c).2.2 (R y c) (hr y c) (h0 y c) (hsize y c)
  obtain ⟨w, hw⟩ := choose_indices ht hz n
  refine ⟨(y,w),rfl,?_⟩
  intro i
  unfold tests CutRead.bad
  refine sum_eq_zero fun c _ => ?_
  exact (same_errors _ _ _ _ _ _ _ (hab i) (hbn i) (hw c)).trans (he c i)

end IntervalSums.CutUniformPaths

namespace IntervalSums.CutFormulation.Instance
open CutPaths CutVector Mixed

noncomputable section

variable {Y C I D A E : Type} {n h l B : ℕ} [Fintype C]
    (M : Instance Y C I D A n h l)

/-- This condition includes every update and both endpoint tests.
The summands in the failure count are nonnegative integers. -/
abbrev Passing (B : ℕ) (T : Tables C I) :=
  {x : Expanded Y C n B // ∀ i, M.bad T x i = 0}

theorem uniform_tables :
    let B := CutUniform.bits (M.g n) h (2^l)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      Function.Surjective (fun x : M.Passing B T => x.val.1) := by
  obtain ⟨T,ht,_,hw⟩ := CutUniformPaths.witnesses (Y := Y) M.lev l M.a M.b M.hl
    M.hab M.hbn M.g M.hg M.hg0
  refine ⟨T,ht,fun y => ?_⟩
  obtain ⟨x,hx,hp⟩ := hw M.R M.mono M.zero M.size y
  exact ⟨⟨x,hp⟩,hx⟩

/-- All surviving paths have uniform address error. -/
theorem passing_error (T : Tables C I) {ε : ℝ} (hl : (2 : ℝ) / 2^l ≤ ε) :
    ReadBound M.query (fun x : M.Passing B T => M.bad T x.val) ε
      (fun x => M.actual x.val.1) (fun x => M.output T x.val) := by
  intro x d
  have he := M.error T x.val d
  simp only [x.property (M.query d), if_true] at he ⊢
  exact he.trans hl

variable [Fintype I] [Nonempty I] [Fintype D] [Fintype Y] [DecidableEq C]
    [AddCommGroup E] [Module ℝ E]

/-- One table family works for all positive weights and all exponents,
including the maximum norm, preserving the exact coordinates e. -/
theorem uniform (e : Y → E) {ε : ℝ} (hl : (2 : ℝ) / 2^l ≤ ε) :
    let B := CutUniform.bits (M.g n) h (2^l)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ μ : I → ℝ, (∀ i, 0 < μ i) → (∑ i, μ i) = 1 → ∀ p : Exponent,
        Approx M.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
          ((Lift.simplex (M.Passing B T)).proj (fun x => (e x.val.1, M.output T x.val))) := by
  obtain ⟨T,ht,hw⟩ := M.uniform_tables
  refine ⟨T,ht,?_⟩
  intro μ hμ hs p
  exact approximation_uniform e M.actual _ (M.passing_error T hl)
    (fun x => x.property) (le_trans (by positivity) hl) hμ hs p hw

/-- The uniform vector table also works when a scalar approximation
preserves the expanded marginal used to read its local outputs. -/
theorem joint_uniform {S J U : Type} [Fintype S] [Fintype J] [Nonempty J]
    [AddCommGroup U] [Module ℝ U] (e : Y → E) {μ : I → ℝ}
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    {ε : ℝ} (hl : (2 : ℝ) / 2^l ≤ ε)
    (scalar : S → J) (ν : J → ℝ) (r : Exponent) (η : ℝ) (s : Y → S → ℝ) :
    let B := CutUniform.bits (M.g n) h (2^l)
    let H := convexHull ℝ (Set.range fun y => ((e y, s y), M.actual y))
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ (marg : M.Passing B T → U) (out : U →ₗ[ℝ] E × (D → ℝ) × ℝ)
        (Q : Set (U × (S → ℝ))),
        (∀ x, out (marg x) = (e x.val.1, M.output T x.val, 0)) →
        Approx scalar ν r η (convexHull ℝ (Set.range fun x => (marg x, s x.val.1))) Q →
        CutCompose.JointCover scalar ν r η M.query μ p ε H (CutCompose.project out 0 Q) ∧
        CutCompose.JointCover scalar ν r η M.query μ p ε (CutCompose.project out 0 Q) H := by
  obtain ⟨T,ht,hw⟩ := M.uniform_tables
  refine ⟨T,ht,?_⟩
  intro marg out Q localOutput scalarApprox
  exact CutCompose.joint_uniform e s M.actual (fun x => x.val.1)
    (fun x => M.output T x.val) marg out (fun x => M.bad T x.val) p hμ hs
    (le_trans (by positivity) hl) localOutput (M.passing_error T hl)
    (fun x => x.property) hw scalarApprox

end
end IntervalSums.CutFormulation.Instance
