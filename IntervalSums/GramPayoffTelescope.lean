/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OccurrenceBalance
public import IntervalSums.GramPayoffSelected
public import IntervalSums.GramPayoffEntry
public import IntervalSums.GramPayoffLabelsExit
public import IntervalSums.GramPayoffBandValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From list operations to the terminal score
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "curveOf" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T x : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
set_option quotPrecheck true

local notation "errors" => samplingError (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α curveOf
local notation "copies" => copying (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (payChildren weight curveOf)

include H hx in
theorem node_balance :
    errors x + copies x = exitScore weight x.top - startScore weight x +
      (x.childSum (receiving weight curveOf) - receiving weight curveOf x) := by
  rw [← H.sending_eq curveOf hx, H.exitScore_eq hx]
  unfold samplingError copying startScore sending receiving
  dsimp only
  erw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [band_value,copy_value]
  exact Flow.Tree.role_balance _ _ _ _ _ _ _ _ (H.selected_payment hx j)

include H in
theorem list_telescope :
    T.accumulate (fun x => errors x + copies x) =
      T.total (exitScore weight) - T.accumulate (startScore weight) := by
  rw [Flow.Tree.subtree_telescope T (exitScore weight) (startScore weight)
      (fun x => errors x + copies x) (receiving weight curveOf)
      (fun _ hx => H.node_balance hx), H.receiving_zero curveOf, sub_zero]

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
