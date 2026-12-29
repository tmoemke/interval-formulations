/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPairSample
public import IntervalSums.PacketMarkGate
public import IntervalSums.PacketSelectedNodes
public import IntervalSums.PacketMarkOriginArms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The source occurrences used in the comparison estimate

The selector uses the projected ranks for both blocks and keeps
each source occurrence only at the distance computed from its turns.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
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



variable (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))

local notation "coords" => heights P V μ hμ weighted
local notation "loc" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "enabledAt" => keptDistance P V h dir d
local notation "colorAt" => Cuts.sourceColor dir

def selectPair (R : RankData n V.H) (p : saved) : Option (PairSample m M) :=
  let x := R.index h (src p.tuple).1.lo
  if source h (src p.tuple) ∧ sourceDistance P V m p.tuple h dir = d ∧
      (dir = none ∨ 0 < d.val) ∧ Cuts.present R h x dir then
    some ⟨R.block h x,R.block h (Cuts.dest x dir),p.seed⟩
  else none

def sampledPair (T : Flow.Tree fullTuple) (t : fullTuple) : Option (PairSample m M) :=
  if ha : (G₀).Accepted (T.map Prod.fst) then
    selectPair h dir d (Scale.decoded (Decorated.decode ha).choose_spec.2.1) t.2.2.2.2
  else none

end
end IntervalSums.TurnRead.Physical
