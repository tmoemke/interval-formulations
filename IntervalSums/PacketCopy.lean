/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact cancellation of the copying error

The two outgoing lists can be fixed together, including the marks
of all other roles. Apply any score function to the slots of these
two lists. The weighted mean on the two children and the mean of the
copied slots have the same expectation in every positive group.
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

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)


open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "readAt" => readSelector P V hε hε' μ hμ weighted hn α raw
local notation "drawer" => packetDraw P V hε hε' μ hμ weighted hn α raw
local notation "sideAt" => sideLaw P V hε hε' μ hμ weighted hn weight
local notation "routes" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "keepAt" => packetKeep P V hε hε' μ hμ weighted hn α raw (D := D)

local notation "selectAt" => packetSelector P V hε hε' μ hμ weighted hn α raw (D := D)
local notation "selectorAt" => selectorLaw P V hε hε' μ hμ weighted hn weight α raw
variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

variable (c : PacketKey P V hε hε' μ hμ weighted hn α raw)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (CatalogueData.Note m M (Samples P V) × Sheet m Z) ×
      (CatalogueData.Note m M (Samples P V) × Sheet m Z))

set_option quotPrecheck false
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sides" => sideAt c.1 (c.2.2.1,c.2.1) r
local notation "K" => Lengths.Chosen res r.val.1.val r.val.2.2.val
local notation "J" => Child res r.val.1.val r.val.2.2.val
local notation "slotsAt" => Place res r.val.1.val r.val.2.2.val

set_option quotPrecheck true

def copyGap (W : ℝ) (pay : slotsAt → ℝ) (t : savedTuple) :=
  W * ((sides).avg (fun a => (Law.uniform (J a)).avg (fun i => pay ⟨a,i⟩)) -
    (Law.uniform K).avg (fun i => pay (selectAt c r t i)))

local notation "gapAt" => copyGap P V hε hε' μ hμ weighted hn weight α raw c r (D := D)

theorem packet_copy {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : AcceptedWord P → ℝ)
    (H : G.Feasible ρ (signedTuples p jointAt))
    (hp : 0 < push keepAt (signedTuples p jointAt) (c,tags))
    (hv : Picked P V k hε hε' c.1)
    (hr : r.val.1.val < common (distances P V m c.1) (level P V c.1) r.val)
    (W : ℝ) (pay : slotsAt → ℝ) :
    Flow.Sample.Copy (fiber H keepAt (c,tags)) (gapAt W pay) := by
  letI : Nonempty K := ⟨⟨0,Lengths.copied hr _⟩⟩
  have hn' := sideLaw_normal P V hε hε' μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1) hv r
  exact Signed.copy (I := K) (T := savedTuple) p jointAt keepAt (c,tags) H J sides hn' (selectAt c r)
    W pay (gapAt W pay) hp
    (packet_fixed P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r tags)
    (fun _ _ _ => rfl)

end
end IntervalSums.TurnRead.Physical
