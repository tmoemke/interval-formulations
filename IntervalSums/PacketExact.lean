/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact sampled-target error including preliminary and shift costs

Summing the tuple-local exact payoff covers the address set exactly
once. Physical coordinates pay only the shift and preliminary errors.
For weighted coordinates the additional term consists exclusively of
retained incidences with failed endpoint certification, evaluated on
the actual sampled rank vector.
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

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

include H

def exactSum (w : Z → ℝ) :=
  T.total (fun t => ∑ z, if t.2.2.2.2.targets z then
    w z * t.2.2.2.2.exactPayoff H.ranks z else 0)

def preliminary (w : Z → ℝ) :=
  3 * ε / 8 * IntervalSums.mass w + H.ranks.penalty P (Scale.levels P V) w m / 9

theorem exact_error (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) - H.exactSum w| ≤
      H.preliminary w + lostMass H.ranks P (heights P V μ hμ weighted) m M w := by
  rw [exactSum,H.exact_targets,preliminary,add_assoc]
  exact H.exact_lost w

theorem exact_physical {Q : ℝ} (hw : weighted = false)
    (hQ : 1 ≤ Q) (hcover : Q ≤ 2^m) (hphys : (n:ℝ)/Q ≤ 2^M) (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) - H.exactSum w| ≤ H.preliminary w := by
  have he : lostMass H.ranks P (heights P V μ hμ weighted) m M w = 0 :=
    sum_eq_zero fun z _ => if_neg (lost_physical _ _ hn (congrArg EndpointMode.ordinary hw) hQ hcover hphys z)
  simpa only [he,add_zero] using H.exact_error w

end VerifierTree

end
end IntervalSums.TurnRead.Physical
