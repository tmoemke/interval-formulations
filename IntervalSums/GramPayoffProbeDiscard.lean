/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProbeDiscard
public import IntervalSums.GramPayoffProbeStart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Permutation invariance of a discarded source list
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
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

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "fullTuple" => Ports.Tuple (Choice P V k) (envAt) D

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (listAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)

open Signed Flow

theorem listPlan_symmetric {C J Y : Type} [DecidableEq Y] (key : fullTuple → Y)
    (a : Y) (read : fullTuple → J → C)
    (h : ∀ v, Picked P V k v → ∀ b j,
      ((cat).annotated trees grammarAt runs v b j).choices.Symmetric key a read) :
    let L := (fun ω => ((planAt).edges.feasible ω).law)
    ∀ ω (σ : Equiv.Perm J) (f : (J → C) → ℝ),
      localTotal L key a (fun t => f (read t ∘ σ)) ω =
        localTotal L key a (fun t => f (read t)) ω := by
  intro L ω σ f
  simp only [L,localTotal,
    listPlan_total (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe]
  refine Finset.sum_congr rfl fun v _ => ?_
  apply Law.avg_congr
  intro j _
  let b := (Law.uniform (PhysicalSeeds m M)).draw j
  let c := (cat).pick ω v b
  by_cases hv : 0 < (trees ω).count v
  · exact h v ⟨ω,hv⟩ b c ω σ f
  have hz : ((cat).annotated trees grammarAt runs v b c).view.mass ω = 0 := by
    change (runs v b c).view.mass ω = _
    rw [listRun_view,CatalogueData.at_mass,if_neg (fun h => hv h.1)]
  have he := ((cat).annotated trees grammarAt runs v b c).absent ω hz
  exact (he _).trans (he _).symm

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
