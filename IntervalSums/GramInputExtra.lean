/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramModel
public import IntervalSums.GramSitesAtHeight
public import IntervalSums.GramExtraReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Supplemental readers from a rational input

The real reduction specifies the types of the columns. The runtime
height comes from the rational scale table.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] {P : Instance n A S I Z}
    {μ : I → ℝ} (d : Gram.Input P μ) (ε : ℚ) (q : Enumerate.Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P (d.model ε q hn he he')) w)
    (level : I → ℕ) (anchor : I × Bool → ℕ)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = (heights P (d.model ε q hn he he') μ hμ weighted).T h i)

local notation "V₀" => d.model ε q hn he he'
local notation "H₀" => Scale.Rational.Table.height (d.plan ε q)
local notation "Tuple" => Decor P X δ H₀ D (TurnRead.rules k)
local notation "E₀" => heights P V₀ μ hμ weighted
local notation "E₁" => heights P V₀ μ hμ false

private def directInput (z : Z) (seed : PhysicalSeeds m M) (τ : Tag n m)
    (e : PairRows M P V₀ μ hμ weighted z τ)
    (f : ∀ i, (T (F.level z) i : ℝ) = (E₀).T (RankData.level P (Scale.levels P V₀) z) i) :
    Test Tuple :=
  (Literal.indicator (H := H₀) F z (T (F.level z)) M τ).both (Literal.pair fun b =>
    let k := Raw.distance H₀ m (F.level z) τ.2.1 τ.1 b
    let hk : k = offset P V₀ z b τ := Literal.computed_distance P V₀ z τ b F
    Raw.rationalBelow (H := H₀) (T (F.level z)) (Literal.cut (H := H₀) F z (if b then 2 else 0))
      (F.level z) 0 0 k M
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (Literal.computed_header P V₀ μ hμ weighted z τ b F (T (F.level z)) f M) (seed k)
      (hk.symm ▸ e b : Origin.RawColumns k M (header M P V₀ μ hμ weighted z b τ)))

private def pairInput (ht' : ∀ h i, (T h i : ℝ) = (E₁).T h i)
    (z : Z) (seed : PhysicalSeeds m M) (τ : PairTag n H₀ m) (e : PairSlice M P V₀ μ hμ z τ) :
    Test Tuple :=
  let g := Literal.sitesAtHeight H₀ (F.level z) (Literal.F_le P V₀ z F) τ e.1
  have hg : g = pairSites P V₀ z τ e.1 := Literal.sitesAtHeight_eq P V₀ z τ F e.1
  let y : Slice M E₁ g := hg.symm ▸ e.2
  (Literal.pairReader (H := H₀) (Literal.cut (H := H₀) F z 1) (F.level z)
    (fun b => Literal.cut (H := H₀) F z (if b then 2 else 0)) (T (F.level z)) M τ).both
      (Literal.rationalJoint (H := H₀) E₁ seed g y T ht')

include ht in
def localInput : Extra m M P V₀ μ hμ weighted → Test Tuple
  | .inl j => directInput d ε q hn he he' hμ weighted m M F T j.1 j.2.1 j.2.2.1 j.2.2.2 (by
        intro i
        have e : F.level j.1 = RankData.level P (Scale.levels P V₀) j.1 := congrFun F.level_eq j.1
        exact (ht (F.level j.1) i).trans (congrArg (fun l => (E₀).T l i) e))
  | .inr (.inl j) => Incidence.rationalSite (H := H₀) m M E₀ T ht j
  | .inr (.inr j) => Incidence.feeTest (H := H₀) m M T level anchor (fun z => Literal.cut (H := H₀) F z 1) F.level j

def codedInput (ht' : ∀ h i, (T h i : ℝ) = (E₁).T h i) :
    CompressedExtra P V₀ μ hμ m M → Test Tuple
  | .inl j => Incidence.smallSite (H := H₀) m M E₁ T ht' j
  | .inr (.inl j) => Incidence.overlap (H := H₀) level anchor j
  | .inr (.inr (.inl j)) =>
      pairInput d ε q hn he he' hμ m M F T ht' j.1 j.2.1 j.2.2.1 j.2.2.2
  | .inr (.inr (.inr j)) => Incidence.feeTest (H := H₀) m M T level anchor (fun z => Literal.cut (H := H₀) F z 1) F.level j

include ht in
theorem localInput_eq :
    localInput (X := X) (δ := δ) (D := D) (k := k)
      d ε q hn he he' hμ weighted m M F level anchor T ht =
    localExtra P V₀ μ hμ weighted m M F level anchor T ht := by
  funext j
  rcases j with j|j|j <;> rfl

theorem codedInput_eq (ht' : ∀ h i, (T h i : ℝ) = (E₁).T h i) :
    codedInput (X := X) (δ := δ) (D := D) (k := k)
      d ε q hn he he' hμ m M F level anchor T ht' =
    codedExtra P V₀ μ hμ m M F level anchor T ht' := by
  funext j
  rcases j with j|j|j|j <;> rfl

end IntervalSums.TurnRead.Physical.Build
