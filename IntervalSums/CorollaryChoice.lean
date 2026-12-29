/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryCells
public import IntervalSums.PacketExactParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing the anchor measure from the distinct endpoint cap

For small norm exponents the original query weights suffice.
Otherwise use a representative query for each anchor and height.
The internal cuts of the requested addresses remain unrestricted.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (ν : I → ℝ) (p : Mixed.Exponent) {Q : ℝ}

theorem anchorChoice (hn : 0 < n) (hν : ∀ i, 0 < ν i)
    (ha : HeightCap P.query (Scale.levels P V) k) (hQ : 0 < Q) (hc : Q ≤ (2:ℝ)^m) :
    ∃ (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      AnchorCase (heights P V μ hμ true) ν p m (moment p k Q) := by
  rcases weightedCase_spec p k hQ hc with ⟨_,hw⟩|⟨_,hx⟩
  · exact ⟨ν,fun i => (hν i).le,Or.inl ⟨rfl,Or.inl ⟨rfl,hw⟩⟩⟩
  exact ⟨_,HeightCap.nonneg P.query (Scale.levels P V),
    Or.inr (HeightCap.exact _ _ ha hn hx)⟩

end
end IntervalSums.TurnRead.Physical
