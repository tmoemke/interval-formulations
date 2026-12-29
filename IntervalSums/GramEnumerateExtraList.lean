/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateExtra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage of the complete supplemental test alphabets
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

variable [Fintype Z] [Flat Z] [Flat I]

theorem localExtraList_complete :
    Flat.Complete (localExtraList P V μ hμ weighted m M F T ht) :=
  letI := localExtraAlphabet P V μ hμ weighted m M F T ht
  letI := Incidence.siteKey m M E₀ T ht
  letI := Literal.pairsKey m M P V μ hμ weighted F T ht
  Flat.complete _

theorem codedExtraList_complete :
    Flat.Complete (codedExtraList P V μ hμ m M F T ht') :=
  letI := codedExtraAlphabet P V μ hμ m M F T ht'
  letI := Incidence.smallSiteKey m M E₁ T ht'
  letI := Literal.sliceKey m M P V μ hμ F T ht'
  Flat.complete _

end IntervalSums.TurnRead.Physical.Build
