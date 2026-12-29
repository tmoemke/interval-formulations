/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPartition
public import IntervalSums.PacketInitial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local charge and start budget of a packet

The two charges are separate at depth zero, where a list can be
both initialized and shortened. A target budget is indexed just by
its argument pattern. The band used to look up that budget is zero.
-/
namespace IntervalSums.TurnRead.Physical.Packet
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}
    (a : Packet P V hε hε' μ hμ weighted hn α raw W) (weight : Z → ℝ)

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
end IntervalSums.TurnRead.Physical.Packet
