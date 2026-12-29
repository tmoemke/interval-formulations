/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalWidths
public import IntervalSums.PacketMarkName
public import IntervalSums.PacketVerifierHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical names of descending leaves

The verified name is an observation of the full catalogue key.
On a truthful observation it is the leaf of the physical origin,
independently of the chosen comparison policy.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Comparison.Pivot.Band Anchor.Subdivision.Witness

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "G₀" => base P V k
local notation "N₀" => CatalogueData.Note m M Ω
local notation "U₀" => Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "site" => legalPlacement P V μ hμ mode hn m

open Decorated RankData

def downName (v : Tuple) (b : PhysicalSeeds m M) (j : (book).Key v b)
    (s : Fin 16 × PatternRoles.Route m) (he : Placement.enabled j.1 s)
    (i : Fin (perfect (m-s.2.1.val/2)).size) : Origin.MarkName M s.2.1 :=
  let A := (site v).data (j.1,b) s.1 (PatternRoles.Route.source s.2)
  A.nameAt ((routing P V v (j.1,b)).scope ⟨s,he⟩) (j.2 ⟨s,he⟩) i

theorem downName_pick (v : Tuple) (b : PhysicalSeeds m M) (ω : Ω)
    (s : Fin 16 × PatternRoles.Route m) (he : Placement.enabled ((book).pick ω v b).1 s)
    (i : Fin (perfect (m-s.2.1.val/2)).size)
    (hi : i ∈ ((routing P V v (((book).pick ω v b).1,b)).scope ⟨s,he⟩).K) :
    let A := (site v).data (((book).pick ω v b).1,b) s.1 (PatternRoles.Route.source s.2)
    e.downName v b ((book).pick ω v b) s he i = ⟨A.H,(A.W ω).leaf (A.hz ω) i⟩ := by
  intro A
  exact A.scan_name ((routing P V v (((book).pick ω v b).1,b)).scope ⟨s,he⟩)
    (e.verify v (((book).pick ω v b).1,b) ⟨s,he⟩) ω hi

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
