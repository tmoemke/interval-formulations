/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ListRouting
public import IntervalSums.LocalProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An experiment at every local key

One may query the raw panel in the same experiment and retain any
finite private output. The cases without an occupied witness have
zero mass at every sample and need no routing injection.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight
local notation "marks" => reservedCode P V hε hε' μ hμ weighted hn α
local notation "trees" => pick P V k hε hε'
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k hε hε' v)
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "boundAt" => anchorCut P V μ hμ weighted

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "localView" => CatalogueData.view (cat) trees
local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α v w raw z
local notation "sides" => sideLaw P V hε hε' μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V hε hε' μ hμ weighted hn weight v w
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw z
local notation "sideOK" => sideLaw_normal P V hε hε' μ hμ weighted hn weight v w
local notation "valueOK" => valueLaw_normal P V hε hε' μ hμ weighted hn weight v w
local notation "otherAt" => Installation.other (plant) trees v w z
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k


abbrev probeAt (D : Type) :=
  Parallel.Probe (joint) (fun b i _ => otherAt b i) D

variable (probe : probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

def runAt : ((cat).layout trees).Experiment (Ports.Tuple (Choice P V k) (Sheet m Z) D) :=
  if h : Picked P V k hε hε' v then
    (route h).sample (fun _ => none) sides valuesAt (sideOK h) valueOK
      (fun b i _ => otherAt b i) probe
  else (localView v w z).unused otherAt _

local notation "runHere" => runAt P V hε hε' μ hμ weighted hn weight α hk v w raw z probe

theorem runAt_view : (runHere).view = localView v w z := by
  unfold runAt
  split <;> rfl

def runAt_realize (ω : Samples P V) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω) :
    (runHere).Realization (Ports.erase grammarAt (Sheet m Z) D) ω v
      ((shape).state (edgeOf ω w.2) (edgeNormal ω w.2)) := by
  have h : Picked P V k hε hε' v := ⟨ω,hv⟩
  rw [runAt,dif_pos h]
  exact (route h).sample_realize (fun _ => none) sides valuesAt (sideOK h) valueOK
    (fun b i _ => otherAt b i) probe ω (edgeOf ω w.2) (edgeNormal ω w.2)
    (list_matches P V hε hε' μ hμ weighted hn weight α hk v w raw z h ω hv hw)

end
end IntervalSums.TurnRead.Physical
