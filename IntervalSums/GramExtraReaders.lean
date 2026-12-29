/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCompressed
public import IntervalSums.GramRationalSupplement
public import IntervalSums.GramFeeReader
public import IntervalSums.GramOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable tests for the supplemental columns of both tables
-/
namespace IntervalSums.TurnRead.Physical.Build
open Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)
    (level : I → ℕ) (anchor : I × Bool → ℕ)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)
local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

abbrev CompressedExtra :=
  SmallSites m M E₁ ⊕ (Site n V.H m ⊕ I × Bool) ⊕ PairColumn m M P V μ hμ ⊕ ((I × Bool) ⊕ Z)

include ht in
def localExtra : Extra m M P V μ hμ weighted → Test Tuple
  | .inl j => Literal.rationalDirect P V μ hμ weighted j.1 j.2.1 j.2.2.1 j.2.2.2
      F (T (F.level j.1)) (by
        intro i
        have e : F.level j.1 = RankData.level P (Scale.levels P V) j.1 := congrFun F.level_eq j.1
        exact (ht (F.level j.1) i).trans (congrArg (fun l => (E₀).T l i) e))
  | .inr (.inl j) => Incidence.rationalSite m M E₀ T ht j
  | .inr (.inr j) => Incidence.feeTest m M T level anchor (fun z => Literal.cut F z 1) F.level j

def codedExtra (ht' : ∀ h i, (T h i : ℝ) = (E₁).T h i) :
    CompressedExtra P V μ hμ m M → Test Tuple
  | .inl j => Incidence.smallSite m M E₁ T ht' j
  | .inr (.inl j) => Incidence.overlap level anchor j
  | .inr (.inr (.inl j)) =>
      Literal.rationalCompressed P V μ hμ j.1 j.2.1 j.2.2.1 j.2.2.2 F T ht'
  | .inr (.inr (.inr j)) => Incidence.feeTest m M T level anchor (fun z => Literal.cut F z 1) F.level j

end IntervalSums.TurnRead.Physical.Build
