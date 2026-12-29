/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildRun
public import IntervalSums.AnnotatedTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realization of the list experiment with common edge laws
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
    (hk : m + Full.cap m ≤ k)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "edgeOf" => listEdge P V μ hμ weighted hn weight α

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "edgeNormal" => listEdge_normal P V μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

def listRun (v : Choice P V k) (b : PhysicalSeeds m M) (j : (cat).Key v b) :=
  runAt P V μ hμ weighted hn weight α hk v (j.1,b) j.2 (probe v (j.1,b) j.2)

local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

theorem listRun_view (v : Choice P V k) (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    (runs v b j).view = (cat).atKey trees v b j :=
  runAt_view P V μ hμ weighted hn weight α hk v (j.1,b) j.2 (probe v (j.1,b) j.2)

def listRun_realize (ω : Legal (TurnRead.base P V k)) (v : Choice P V k)
    (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m M) :
    (runs v b ((cat).pick ω v b)).Realization (Ports.erase grammarAt (Sheet m Z) D) ω v
      ((shape).state (edgeOf ω b) (edgeNormal ω b)) :=
  let j := (cat).pick ω v b
  runAt_realize P V μ hμ weighted hn weight α hk v (j.1,b) j.2
    (probe v (j.1,b) j.2) ω hv rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
