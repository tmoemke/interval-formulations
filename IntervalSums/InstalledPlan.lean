/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.InstalledRun
public import IntervalSums.AnnotatedTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The installed list sampler on the shifted grammar

All occupied tuples use the same common state laws at once. The seed
and the deterministic observation travel together with the lists.
The private data can store the complete paired draw and selected raw
answers. The choice of score has no effect on the tree law.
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
    (hk : m + Full.cap m ≤ k)
local notation "trees" => pick P V k hε hε'
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "fullTuple" => Ports.Tuple (Choice P V k) (envAt) D

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

def listRun (v : Choice P V k) (b : PhysicalSeeds m M) (j : (cat).Key v b) :=
  runAt P V hε hε' μ hμ weighted hn weight α hk v (j.1,b) raw j.2 (probe v (j.1,b) j.2)

local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw probe

theorem listRun_view (v : Choice P V k) (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    (runs v b j).view = (cat).atKey trees v b j :=
  runAt_view P V hε hε' μ hμ weighted hn weight α hk v (j.1,b) raw j.2 (probe v (j.1,b) j.2)

def listRun_realize (ω : Samples P V) (v : Choice P V k)
    (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m M) :
    (runs v b ((cat).pick ω v b)).Realization (Ports.erase grammarAt (Sheet m Z) D) ω v
      ((shape).state (edgeOf ω b) (edgeNormal ω b)) :=
  let j := (cat).pick ω v b
  runAt_realize P V hε hε' μ hμ weighted hn weight α hk v (j.1,b) raw j.2
    (probe v (j.1,b) j.2) ω hv rfl

local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw probe
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw probe

variable [Fintype A] [Fintype S] [Fintype D]
    (x₀ : Word n A) (score : Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z) D → ℝ)

def listPlan : Program.Plan P ((cat).layout trees) :=
  (cat).notedPlan hε hε' runs views shape edgeOf edgeNormal realAt x₀ score

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score

theorem listPlan_total (f : fullTuple → ℝ) (ω : Samples P V) :
    ((planAt).law ω).avg (Flow.Tree.total f) =
      ∑ v, (Flow.Law.uniform (PhysicalSeeds m M)).avg fun b =>
        ((cat).annotated trees grammarAt runs v b ((cat).pick ω v b)).choices.test ω f :=
  (cat).noted_total hε hε' runs views shape edgeOf edgeNormal realAt x₀ score f ω

end
end IntervalSums.TurnRead.Physical
