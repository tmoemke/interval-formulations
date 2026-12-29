/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateLists
public import IntervalSums.GramExtraReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable alphabets of the supplemental tests
-/
namespace IntervalSums.TurnRead.Physical.Build
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Direct Enumerate

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

def localExtraAlphabet [Fintype Z] : Fintype (Extra m M P V μ hμ weighted) := by
  letI := Literal.directColumns m M P V μ hμ weighted F T ht
  letI := Incidence.siteFintype m M E₀ T ht
  unfold Extra
  infer_instance

def codedExtraAlphabet [Fintype Z] : Fintype (CompressedExtra P V μ hμ m M) := by
  letI := Literal.compressedColumns m M P V μ hμ F T ht'
  letI := Incidence.smallSiteFintype m M E₁ T ht'
  unfold CompressedExtra
  infer_instance

def localExtraEquality [DecidableEq Z] [DecidableEq I] :
    DecidableEq (Extra m M P V μ hμ weighted) := by
  letI := Literal.directEq m M P V μ hμ weighted F T ht
  letI := Incidence.siteKey m M E₀ T ht
  letI : DecidableEq (SiteColumns m M E₀) := Flat.equality _
  unfold Extra
  infer_instance

def codedExtraEquality [DecidableEq Z] [DecidableEq I] :
    DecidableEq (CompressedExtra P V μ hμ m M) := by
  letI := Literal.compressedEq m M P V μ hμ F T ht'
  letI := Incidence.smallSiteKey m M E₁ T ht'
  letI : DecidableEq (SmallSites m M E₁) := Flat.equality _
  unfold CompressedExtra
  infer_instance

variable [Fintype Z] [Flat Z] [Flat I]

def localExtraList : List (Extra m M P V μ hμ weighted) :=
  letI := localExtraAlphabet P V μ hμ weighted m M F T ht
  letI := Incidence.siteKey m M E₀ T ht
  letI := Literal.pairsKey m M P V μ hμ weighted F T ht
  Flat.elements _

def codedExtraList : List (CompressedExtra P V μ hμ m M) :=
  letI := codedExtraAlphabet P V μ hμ m M F T ht'
  letI := Incidence.smallSiteKey m M E₁ T ht'
  letI := Literal.sliceKey m M P V μ hμ F T ht'
  Flat.elements _

end IntervalSums.TurnRead.Physical.Build
