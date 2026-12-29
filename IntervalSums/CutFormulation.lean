/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutPaths
public import IntervalSums.CutCompose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 11 on the space of expanded paths

The paths of the input graph are an arbitrary finite type Y. For each
coordinate a common function g bounds the possible cumulative increments
one step at a time. A table index for each coordinate at each cut expands
a path. No low-charge witness or approximation is assumed.

This file verifies both inclusions for the LP on expanded paths and the
guarantee for the signed objective. CutArcLP identifies the compact flow
projection. The running time of the graph construction is separate.
-/

namespace IntervalSums.CutFormulation
open CutPaths CutCounters CutVector Mixed

/-- The levels only need to bracket the scales on the relevant range.
The top level may replace a large scale if it covers the entire prefix.
The letter at cut zero may be a fixed symbol. -/
structure Instance (Y C I D A : Type) (n h l : ℕ) where
  query : D → I
  cut : D → ℕ
  a : I → ℕ
  b : I → ℕ
  scale : C → I → ℝ
  lev : C → I → ℕ
  g : ℕ → ℕ
  R : Y → C → ℕ → ℕ
  arc : Y → D → A
  score : D → A → (C × Bool → ℝ) → ℝ
  hab : ∀ i, a i ≤ b i
  hbn : ∀ i, b i ≤ n
  hj : ∀ d, a (query d) ≤ cut d ∧ cut d ≤ b (query d)
  hl : ∀ c i, lev c i ≤ h
  hs : ∀ c i, 0 < scale c i
  small : ∀ c i, lev c i ≤ l ∨ (2 : ℝ) ^ lev c i ≤ 2 * scale c i
  large : ∀ y c i, scale c i ≤ (2 : ℝ) ^ lev c i ∨ R y c (b i) ≤ 2 ^ lev c i
  hg : StrictMono g
  hg0 : g 0 = 0
  mono : ∀ y c, Nondecreasing (R y c)
  zero : ∀ y c, R y c 0 = 0
  size : ∀ y c j, j < n → R y c (j+1) - R y c j ≤ g (j+1) - g j
  lip : ∀ d c r s t, 0 ≤ t →
    (∀ j, r j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j, |r j - s j| ≤ t) → |score d c r - score d c s| ≤ t

namespace Instance

noncomputable section
variable {Y C I D A E : Type} {n h l B : ℕ} (M : Instance Y C I D A n h l)

def actual (y : Y) (d : D) : ℝ :=
  M.score d (M.arc y d) (CutRead.truth M.query M.cut M.a M.b M.scale M.R y d)

def output (T : Tables C I) (x : Expanded Y C n B) (d : D) : ℝ :=
  M.score d (M.arc x.1 d)
    (CutRead.estimate M.query M.cut M.lev l M.scale (read T ∘ Prod.snd) x d)

variable [Fintype C]

def bad (T : Tables C I) (x : Expanded Y C n B) : I → ℕ := tests M.lev l M.a M.b M.R T x

theorem error (T : Tables C I) :
    ReadBound M.query (M.bad (B := B) T) (2 / 2^l) (M.actual ∘ Prod.fst) (M.output T) :=
  CutRead.read M.query M.cut M.lev l M.a M.b M.scale (M.R ∘ Prod.fst) (read T ∘ Prod.snd)
    M.score (M.arc ∘ Prod.fst) M.hj (fun x => M.mono x.1) M.hs M.small
      (fun x => M.large x.1) M.lip

variable [Nonempty C] [Fintype I] [Nonempty I]
    {ε : ℝ} {μ : I → ℝ}

/-- The list width and the existence of a single low-charge extension
are simultaneous. The extension covers all addresses of the path. -/
theorem extend (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i) {δ : ℝ} (hd : 0 < δ) :
    let B := bits (Fintype.card I) (Fintype.card C) h l δ
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ y : Y, ∃ x : Expanded Y C n B, x.1 = y ∧
        charge ω (M.bad T) x ≤ δ * ∑ i, ω i := by
  obtain ⟨T,ht,_,hw⟩ := witnesses (Y := Y) ω hω hd M.lev l M.a M.b M.hl M.hab M.hbn
    M.g M.hg M.hg0
  exact ⟨T,ht,hw M.R M.mono M.zero M.size⟩

variable [Fintype D]

/-- The true and estimated scores share exactly the same marginals e.
The output LP uses one variable for each expanded path. -/
theorem finite [Fintype Y] [DecidableEq C] [AddCommGroup E] [Module ℝ E]
    (e : Y → E) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {P : ℕ} (hP : 0 < P) {p : Exponent} (hp : Anchor.AtMost P p)
    (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4) :
    let δ := (ε / 4) ^ P
    let B := bits (Fintype.card I) (Fintype.card C) h l δ
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      Approx M.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
        ((budgetLift μ (M.bad (B := B) T) δ).proj (fun x => (e x.1, M.output T x))) := by
  obtain ⟨T,ht,hw⟩ := M.extend μ hμ (by positivity : 0 < (ε / 4)^P)
  simp only [hs,mul_one] at hw
  refine ⟨T,ht,?_⟩
  exact approximation e M.actual Prod.fst (M.error T) (by positivity) hμ hs hP hp hε.le
    (quarter_budget hP (by positivity) hl) hw

def penalized (T : Tables C I) (cost : Y → ℝ) (w : D → ℝ)
    (x : Expanded Y C n B) : ℝ :=
  CutVector.value w (cost x.1) (M.output T x) - charge (alpha M.query w) (M.bad T) x

/-- The tables depend on the absolute query weights. The exact cost may
be changed afterwards. Every maximizer has the guarantee. -/
theorem signed (w : D → ℝ) (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4) :
    let B := bits (Fintype.card I) (Fintype.card C) h l (ε / 4)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ cost : Y → ℝ, ∀ x : Expanded Y C n B,
        (∀ z : Expanded Y C n B, M.penalized T cost w z ≤ M.penalized T cost w x) →
        ∀ y, CutVector.value w (cost y) (M.actual y) - ε * mass w ≤
          CutVector.value w (cost x.1) (M.actual x.1) := by
  obtain ⟨T,ht,hw⟩ := M.extend (alpha M.query w) (alpha_nonneg M.query w)
    (by positivity : 0 < ε / 4)
  simp_rw [sum_alpha] at hw
  refine ⟨T,ht,?_⟩
  intro cost x best
  exact penalized_best cost M.actual Prod.fst w (M.error T) (by positivity) hl hw x best

/-- Composing with an approximation to the scalar hull requires a
linear readout of the expanded marginals. The counter witnesses have
already been supplied by the list construction. -/
theorem joint [Fintype Y] [DecidableEq C] [AddCommGroup E] [Module ℝ E]
    {S J U : Type} [Fintype S] [Fintype J] [Nonempty J] [AddCommGroup U] [Module ℝ U]
    (e : Y → E) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {P : ℕ} (hP : 0 < P) {p : Exponent} (hp : Anchor.AtMost P p)
    (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4)
    (scalar : S → J) (ν : J → ℝ) (r : Exponent) (η : ℝ) (s : Y → S → ℝ) :
    let δ := (ε / 4) ^ P
    let B := bits (Fintype.card I) (Fintype.card C) h l δ
    let H := convexHull ℝ (Set.range fun y => ((e y, s y), M.actual y))
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ (marg : Expanded Y C n B → U) (out : U →ₗ[ℝ] E × (D → ℝ) × ℝ)
        (Q : Set (U × (S → ℝ))),
        (∀ x, out (marg x) = (e x.1, M.output T x, charge μ (M.bad T) x)) →
        Approx scalar ν r η (convexHull ℝ (Set.range fun x => (marg x, s x.1))) Q →
        CutCompose.JointCover scalar ν r η M.query μ p ε H (CutCompose.project out δ Q) ∧
        CutCompose.JointCover scalar ν r η M.query μ p ε (CutCompose.project out δ Q) H := by
  obtain ⟨T,ht,hw⟩ := M.extend μ hμ (by positivity : 0 < (ε / 4)^P)
  simp only [hs,mul_one] at hw
  refine ⟨T,ht,?_⟩
  intro marg out Q localOutput scalarApprox
  exact CutCompose.joint_of_witnesses e s M.actual Prod.fst (M.output T)
    marg out (M.bad T) _ _ hP hp hμ hs (by positivity) hε.le
    (quarter_budget hP (by positivity) hl) localOutput (M.error T) hw scalarApprox

end
end Instance
end IntervalSums.CutFormulation
