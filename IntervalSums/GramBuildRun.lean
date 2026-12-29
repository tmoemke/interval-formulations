/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildRouting
public import IntervalSums.LocalProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local paired experiments at every key of the legal catalogue
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "edgeOf" => listEdge P V μ hμ weighted hn weight α

variable (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k v)
local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "localView" => CatalogueData.view (cat) trees
local notation "joint" => pairDraw P V μ hμ weighted hn α v w z
local notation "sides" => sideLaw P V μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V μ hμ weighted hn weight v w
local notation "route" => listRouting P V μ hμ weighted hn weight α hk v w z
local notation "sideOK" => sideLaw_normal P V μ hμ weighted hn weight v w
local notation "valueOK" => valueLaw_normal P V μ hμ weighted hn weight v w
local notation "otherAt" => Installation.other (plant) trees v w z
local notation "edgeNormal" => listEdge_normal P V μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k

abbrev probeAt (D : Type) :=
  Parallel.Probe (joint) (fun b i _ => otherAt b i) D

variable (probe : probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

def runAt : ((cat).layout trees).Experiment (Ports.Tuple (Choice P V k) (Sheet m Z) D) :=
  if h : Picked P V k v then
    (route h).sample (fun _ => none) sides valuesAt (sideOK h) valueOK
      (fun b i _ => otherAt b i) probe
  else (localView v w z).unused otherAt _

local notation "runHere" => runAt P V μ hμ weighted hn weight α hk v w z probe

theorem runAt_view : (runHere).view = localView v w z := by
  unfold runAt
  split <;> rfl

def runAt_realize (ω : Legal (TurnRead.base P V k)) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω) :
    (runHere).Realization (Ports.erase grammarAt (Sheet m Z) D) ω v
      ((shape).state (edgeOf ω w.2) (edgeNormal ω w.2)) := by
  have h : Picked P V k v := ⟨ω,hv⟩
  rw [runAt,dif_pos h]
  exact (route h).sample_realize (fun _ => none) sides valuesAt (sideOK h) valueOK
    (fun b i _ => otherAt b i) probe ω (edgeOf ω w.2) (edgeNormal ω w.2)
    (list_matches P V μ hμ weighted hn weight α hk v w z h ω hv hw)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
