/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSelected
public import IntervalSums.PacketEntry
public import IntervalSums.PacketLabelsExit
public import IntervalSums.PacketBandValue
public import IntervalSums.OccurrenceBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From list operations to the terminal score

At a start use the population value at the local forecast. At a stop
pay the recorded list using just the final tuple. Intermediate payments
cancel exactly along the edges of every witnessed tree.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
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
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)


local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "addr" => (pkt).location
local notation "f" => paymentScore weight curveOf x r
local notation "slotsAt" => payChildren weight curveOf addr (x.top.2.2.1,x.top.2.2.2.1) r x.branches
local notation "topOn" => (src (pkt).tuple).2 ≠ none
local notation "goOn" => 0 < level P V (pkt).tuple ∧ (pkt).More r
set_option quotPrecheck true


local notation "errors" => samplingError P V hε hε' μ hμ weighted hn weight α raw curveOf
local notation "copies" => copying P V hε hε' μ hμ weighted hn weight α raw (payChildren weight curveOf)

include H hx in
set_option maxHeartbeats 600000 in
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
end IntervalSums.TurnRead.Physical
