/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCanonicalBase
public import IntervalSums.UniformScalar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical and scalar coded scores

The identity holds for any proposed pattern, including the empty
pattern. No assumption on successful endpoint certification is needed.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)
local notation "D₀" => heights P V μ hμ false
local notation "rule" => Site.rule D₀ α s
local notation "D₁" => heights P V μ hμ (EndpointMode.coded rule)
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "turn" => Turns.memory (Full.cap m) j₀

theorem coded_label (p : Pattern) (b : Bool) :
    (D₁).canonicalLabel R seed α h₀ j₀ p b ((D₁).T h₀ ((D₁).anchor ((P.addr z).index,b))) =
      coarse m (bands P V z m turn p.val) (codedCount P V μ hμ α s R seed z p.val b)
        (distance P V z m turn p.val b).val := by
  have he : (D₁).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by
    cases b <;> rfl
  unfold Heights.canonicalLabel Heights.pairLabel
  rw [he,Heights.pairVector,point_count _ (Origin.vector_ordered _ _ ()) _ (Cuts.request_upper ..)]
  rw [coded_origin,coded_pair_policy,coded_coordinates]
  rfl

theorem canonical_coded (sel : Bool → Option Bool) :
    canonicalPayoff P V μ hμ (EndpointMode.coded rule) α R seed z sel =
      codedPayoff P V μ hμ α s R seed z sel := by
  unfold canonicalPayoff codedPayoff evaluate
  split
  · rename_i h
    let p : Pattern := ⟨sel,h⟩
    exact congrArg₂ (Target.payoff P (Scale.levels P V) p (2^bands P V z m turn sel) z
      (Target.bucket (2^bands P V z m turn sel) h₀ (R.r (P.addr z).cut)))
      (coded_label P V μ hμ α s R seed z p false) (coded_label P V μ hμ α s R seed z p true)
  rfl

end
end IntervalSums.TurnRead.Physical.Direct
