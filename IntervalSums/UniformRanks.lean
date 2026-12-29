/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketIncidenceMean
public import IntervalSums.PacketRankValue
public import IntervalSums.PacketRawPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Projected ranks for a tree using arbitrary endpoint information

The physical comparison uses the unweighted cut coordinates on the
projected ranks regardless of how the packet selected its endpoints.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

def Direct.physicalRanks (T : Flow.Tree fullTuple) : RankData n V.H :=
  if h : (TurnRead.base P V k).Accepted (T.map Prod.fst) then
    Scale.decoded (Decorated.decode h).choose_spec.2.1
  else ⟨fun _ => 0,fun _ _ _ => le_rfl,fun _ => Nat.two_pow_pos _⟩


def Direct.physicalValue (w : Z → ℝ) (T : Flow.Tree fullTuple) :=
  ∑ z, w z * rawPayoff P V μ hμ false m M (Direct.physicalRanks T) z
    (rankSelection P V μ hμ false m M (Direct.physicalRanks T) z)

theorem VerifierTree.physicalRanks_eq (H : VerifierTree weight hk probe T) :
    Direct.physicalRanks T = H.ranks := by
  rw [Direct.physicalRanks,dif_pos H.projected]
  rfl

end
end IntervalSums.TurnRead.Physical
