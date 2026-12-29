/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramExtraReaders
public import IntervalSums.GramSlackFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Interpreting the supplemental tests on an arbitrary family of legal trees

The index set can be the legal derivations themselves or the shifts of
accepted words. The score and every supplemental entry are identified
before taking any average. For a compressed site the physical record
is obtained by restoring its index.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable section

variable {n k : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)
    (level : I → ℕ) (anchor : I × Bool → ℕ) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)
    (hl : ∀ i, level i = (Scale.levels P V).height i)
    (ha : ∀ j, anchor j = if j.2 then (P.query j.1).b.val else (P.query j.1).a.val)
    (R : Ω → RankData n V.H) (ω : Ω)
    {x : Flow.Tree (Choice P V k)} (hx : (base P V k).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = (R ω).r i) (hk : Full.cap m ≤ k)

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

def localRows : Extra m M P V μ hμ weighted → ℝ
  | .inl j => records m M P V μ hμ weighted R ω j
  | .inr (.inl j) => siteRecords m M E₀ R ω j
  | .inr (.inr j) => Incidence.feeRow P V E₀ M m (R ω) j

def codedRows : CompressedExtra P V μ hμ m M → ℝ
  | .inl j => siteRecords m M E₁ R ω (restoreSite E₁ j)
  | .inr (.inl j) => Site.coverRows m E₁ R ω j
  | .inr (.inr (.inl j)) => pairRecords m M P V μ hμ R ω j
  | .inr (.inr (.inr j)) => Incidence.feeRow P V E₁ M m (R ω) j

include ht in
private theorem coord_eq (z : Z) (i : ℕ) :
    (T (F.level z) i : ℝ) = (E₀).T (RankData.level P (Scale.levels P V) z) i := by
  rw [F.level_eq]
  exact ht _ _

include hx hr hk

include ht in
theorem score_value (z : Z) :
    ((Literal.output F z (T (F.level z)) M m).eval x : ℝ) =
      rawPayoff P V μ hμ weighted m M (R ω) z
        (rankSelection P V μ hμ weighted m M (R ω) z) :=
  Literal.output_value P V μ hμ weighted (R ω) z hx hr _ M
    (coord_eq P V μ hμ weighted F T ht z) ((show m ≤ Full.cap m by unfold Full.cap; omega).trans hk) hk F

include hl ha

include ht in
private theorem price_value (j : (I × Bool) ⊕ Z) :
    ((Incidence.feeTest m M T level anchor (fun z => Literal.cut F z 1) F.level j).eval x : ℝ) =
      Incidence.feeRow P V E₀ M m (R ω) j :=
  Incidence.feeTest_value m M T level anchor _ _ V E₀ ht hl ha
    (fun z => Literal.cut_eq F z 1) (congrFun F.level_eq) hk hx hr j

include ht in
theorem localExtra_value (j : Extra m M P V μ hμ weighted) :
    ((localExtra P V μ hμ weighted m M F level anchor T ht j).eval x : ℝ) =
      localRows P V μ hμ weighted m M R ω j := by
  rcases j with ⟨z,s,τ,e⟩|j|j
  · rw [localExtra,Literal.rationalDirect_eq]
    exact Literal.direct_value P V μ hμ weighted R z s τ e F _ ω hx hr
      (coord_eq P V μ hμ weighted F T ht z) ((show m ≤ Full.cap m by unfold Full.cap; omega).trans hk) hk
  · rw [localExtra,Incidence.rationalSite_eq]
    exact Incidence.siteTest_value m M E₀ R ω hx hr hk j
  exact price_value P V μ hμ weighted m M F level anchor T ht hl ha R ω hx hr hk j

include ht' in
theorem codedExtra_value (j : CompressedExtra P V μ hμ m M) :
    ((codedExtra P V μ hμ m M F level anchor T ht' j).eval x : ℝ) =
      codedRows P V μ hμ m M R ω j := by
  rcases j with j|j|⟨z,s,τ,e⟩|j
  · rw [codedExtra,Incidence.smallSite_eq]
    exact Incidence.siteTest_value m M E₁ R ω hx hr hk _
  · exact Incidence.overlap_value level anchor E₁ hl ha R ω hx hr hk j
  · rw [codedExtra,Literal.rationalCompressed_eq]
    exact Literal.compressed_value P V μ hμ R z s τ e _ ω hx hr
      (coord_eq P V μ hμ false F T ht' z) ((show m ≤ Full.cap m by unfold Full.cap; omega).trans hk) hk
  exact price_value P V μ hμ false m M F level anchor T ht' hl ha R ω hx hr hk j

end
end IntervalSums.TurnRead.Physical.Build
