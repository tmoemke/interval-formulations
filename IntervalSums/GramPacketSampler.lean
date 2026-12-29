/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersSite
public import IntervalSums.GramInterpretEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A packet sampler over the derivations of the printed grammar

The policy and the state enlargement are data of the proof for one
objective. They do not appear in the matrix. The layout against which
the tuple laws have to be checked is fixed by the legal placement.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n) (m M : ℕ)

local notation "Tuple" => Choice P V k
local notation "trees" => fun ω : Legal (base P V k) => ω.val

set_option genInjectivity false in
structure PacketPlan where
  verify : ∀ (v : Tuple) (w : Key n m M), (routing P V v w).Y → Policy
  search : ∀ (v : Tuple) (_ : Key n m M),
    Reserved (distances P V m v) (level P V v) → Bool → Policy
  U : Type
  T : Type
  states : Fintype U
  labels : Fintype T
  eqU : DecidableEq U
  eqT : DecidableEq T
  system : System U T
  proj : Projection system (base P V k)
  draws : Tuple → ((legalInstall P V μ hμ mode hn m M verify search).catalogue.layout trees).Choices T
  edges : Layout.Edges proj trees draws

end
end IntervalSums.TurnRead.Physical.Build.Closed
