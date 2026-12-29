/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReady
public import IntervalSums.GramExtraReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State and weight bounds for the rational supplemental tables

The bounds on the address tests use the physical interpretation of
the coordinates. The bounds on the fee tests only use the dyadic
factor in the common denominator.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {B d b c n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)
    (level : I → ℕ) (anchor : I × Bool → ℕ)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)
local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

theorem localExtra_ready (hn : 0 < n) (a : Allowance B n V.H m) (l : Limits m c d b)
    (j : Extra m M P V μ hμ weighted) : Ready B readerPower d b
      (localExtra P V μ hμ weighted m M F level anchor T ht j : Test Tuple) := by
  rcases j with j|j|j
  · rw [localExtra,Literal.rationalDirect_eq]
    have ht' : ∀ i, (T (F.level j.1) i : ℝ) = (E₀).T (RankData.level P (Scale.levels P V) j.1) i := by
      intro i
      rw [← F.level_eq]
      exact ht _ _
    have h := Literal.direct_states (X := X) (δ := δ) (D := D) (k := k)
      P V μ hμ weighted j.1 j.2.1 j.2.2.1 j.2.2.2 F _ ht' hn
    refine ⟨h.trans (a.reader (Literal.direct_fits a.enough a.length a.marks a.subsets)
      (by decide)),?_⟩
    exact (Literal.direct_signs (X := X) (δ := δ) (D := D) (k := k)
      P V μ hμ weighted j.1 j.2.1 j.2.2.1 j.2.2.2 F (T (F.level j.1))).weights l.pos l.le
  · rw [localExtra,Incidence.rationalSite_eq]
    exact site_ready a l E₀ j
  rw [localExtra]
  exact fee_ready a l T level anchor (fun z => Literal.cut F z 1) F.level j

theorem codedExtra_ready (ht' : ∀ h i, (T h i : ℝ) = (E₁).T h i)
    (hn : 0 < n) (a : Allowance B n V.H m) (l : Limits m c d b)
    (j : CompressedExtra P V μ hμ m M) : Ready B readerPower d b
      (codedExtra P V μ hμ m M F level anchor T ht' j : Test Tuple) := by
  rcases j with j|j|j|j
  · rw [codedExtra,Incidence.smallSite_eq]
    exact site_ready a l E₁ _
  · rw [codedExtra]
    exact ⟨(Incidence.overlap_states (P := P) (X := X) (δ := δ) (D := D) (k := k)
      level anchor j).trans (a.reader a.overlap (by decide)),
      (Incidence.overlap_signs (P := P) (X := X) (δ := δ) (D := D) (k := k)
        level anchor j).weights l.pos l.le⟩
  · rw [codedExtra,Literal.rationalCompressed_eq]
    have he : ∀ i, (T (F.level j.1) i : ℝ) = (E₁).T (RankData.level P (Scale.levels P V) j.1) i := by
      intro i
      rw [← F.level_eq]
      exact ht' _ _
    have h := Literal.compressed_states (X := X) (δ := δ) (D := D) (k := k)
      P V μ hμ j.1 j.2.1 j.2.2.1 j.2.2.2 _ he hn
    exact ⟨h.trans (a.reader a.compressed le_rfl),
      (Literal.compressed_signs (X := X) (δ := δ) (D := D) (k := k)
        P V μ hμ j.1 j.2.1 j.2.2.1 j.2.2.2 (T (F.level j.1))).weights l.pos l.le⟩
  rw [codedExtra]
  exact fee_ready a l T level anchor (fun z => Literal.cut F z 1) F.level j

end IntervalSums.TurnRead.Physical.Build
