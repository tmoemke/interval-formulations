/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactSample
public import IntervalSums.PacketRankValue
public import IntervalSums.PacketRawTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The rank-only score before final cell ambiguities are removed

Both the selected pattern and the subdivision payoff are computed
from the projected ranks. No sampled seed or policy enters this score.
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
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

def rawValue (w : Z → ℝ) (T : Flow.Tree fullTuple) :=
  ∑ z, w z * rawPayoff P V μ hμ weighted m M (packetRanks T) z
    (rankSelection P V μ hμ weighted m M (packetRanks T) z)

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

theorem rawValue_eq (w : Z → ℝ) :
    rawValue w T = ∑ z, w z * rawPayoff P V μ hμ weighted m M H.ranks z
      ((H.targetPacket z).selection z) := by
  rw [rawValue,H.packetRanks_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (H.targetPacket z).selection z = _ := H.rank_selection (t := H.targetTuple z)
    (node_count (T := T) (H.targetNode z)) (H.target_spec z)
  rw [he]

end VerifierTree
end
end IntervalSums.TurnRead.Physical

