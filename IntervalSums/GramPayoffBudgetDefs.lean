/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffPartition
public import IntervalSums.GramPayoffInitial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local charge and start budget of a packet
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.Packet
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {α : I → ℝ}
    (a : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (weight : Z → ℝ)

def roleCost (r : a.Roles) : ℝ :=
  let c := Lengths.charge (q (distances P V m a.tuple) (level P V a.tuple) r.val)
    r.val.1.val r.val.2.2.val (a.total weight r.val)
  if (src a.tuple).2 ≠ none then
    (if r.val.1.val = 0 then c else 0) + (if a.More r then c else 0)
  else 0

def cost : ℝ := ∑ r : a.Roles, a.roleCost weight r

def startBudget (p : Pattern) : ℝ :=
  let j : Role m := (0,p,0)
  let d := common (distances P V m a.tuple) (level P V a.tuple) j
  if (src a.tuple).2 ≠ none ∧ 0 < d then 288 * a.total weight j / (↑(2 ^ d : ℕ) : ℝ)
  else 0

def budget : ℝ := ∑ p : Pattern, a.startBudget weight p

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.Packet
