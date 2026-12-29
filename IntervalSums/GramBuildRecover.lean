/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildSupport
public import IntervalSums.GramLegalPayment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering redundant scan annotations from private tuple data

A retained scan supplies the tuple, seed, header and verification transcript
at every positive local realization. Reattaching them preserves all ports,
the projected tree, and the witness property at every occurrence. This
transfers the mark and width theorems to the original experiment.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketExperiment

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "Ω" => Legal (base P V k)
local notation "N₀" => CatalogueData.Note m M Ω
local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "op" => e.withScan.withKeys
local notation "new" => (op).plan

theorem mass_of_origin {t : e.plan.T} {ω : Ω} (ht : e.Origin t ω) :
    0 < Layout.Choices.mass e.plan.draws ω t := by
  obtain ⟨hv,b,j,hj,he⟩ := ht
  let a := assignment book e.run e.view e.format e.edge e.normal e.real
  exact LegalPackets.local_mass_of_draw (D := e.plan.draws) a ω t hv b
    (show 0 < (Fintype.card (PhysicalSeeds m M) : ℝ)⁻¹ by positivity) j hj he

/-- All origins of a positive tuple have the same complete local key. -/
structure Retained where
  scan : e.plan.T → e.Scan
  correct : ∀ t ω, e.Origin t ω →
    scan t = ⟨e.plan.proj.tuple t,e.seedAt t,(book).pick ω (e.plan.proj.tuple t) (e.seedAt t)⟩

namespace Retained
variable {e} (r : e.Retained)

private def attach (a : e.Scan) (t : e.plan.T) : (new).T :=
  Experiment.keep (show Key n m M from (a.2.2.1,a.2.1))
    (Experiment.keep a (show Ports.Tuple (Choice P V k) (N₀ × D) Y from t))

/-- The extra annotations are private. State projection is the identity. -/
def promote : Projection e.plan.system (new).system where
  state := id
  tuple t := attach (e := e) (r.scan t) t
  src _ := rfl
  kids t := by
    change e.plan.system.kids t = (e.plan.system.kids t).map id
    cases e.plan.system.kids t <;> rfl
  root _ h := h

theorem origin {t : e.plan.T} {ω : Ω} (ht : e.Origin t ω) :
    (op).Origin (r.promote.tuple t) ω := by
  have hs := r.correct t ω ht
  obtain ⟨hv,b,j,hj,he⟩ := ht
  have hb : e.seedAt t = b := congrArg e.seedAt he.symm
  rw [hb] at hs
  refine ⟨hv,b,j,hj,?_⟩
  let a : e.Scan := ⟨e.plan.proj.tuple t,b,(book).pick ω (e.plan.proj.tuple t) b⟩
  exact (congrArg (attach (e := e) a) he).trans
    (congrArg (fun c => attach (e := e) c t) hs.symm)

theorem witnesses {x : Flow.Tree e.plan.T} (hx : Witnessed e.plan.draws x) :
    Witnessed (new).draws (x.map r.promote.tuple) := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := LegalPackets.preimage_of_count r.promote.tuple x u hu
  obtain ⟨ω,hω⟩ := hx t ht
  exact ⟨ω,(op).mass_of_origin (r.origin (e.origin_of_mass ω t hω))⟩

theorem ranks (x : Flow.Tree e.plan.T) :
    projectedRanks (new).proj (x.map r.promote.tuple) = projectedRanks e.plan.proj x := by
  unfold projectedRanks
  rw [LegalPackets.map_comp]
  rfl

theorem seed (x : Flow.Tree e.plan.T) : (op).seed (x.map r.promote.tuple) = e.seed x := by
  unfold PacketExperiment.seed
  rw [Flow.Tree.map_top]
  rfl

include r in
theorem marks (hk : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    e.plan.AdditiveMarks e.seed := by
  intro t i F
  obtain ⟨f,hf⟩ := e.additive_marks hk hD t i F
  refine ⟨fun u => f (r.promote.tuple u),?_⟩
  intro x hx hw
  have h := hf _ (r.promote.accepted hx) (r.witnesses hw)
  rw [Flow.Tree.map_total,r.ranks,r.seed] at h
  exact h

include r in
theorem widths (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    e.plan.HasWidths := by
  obtain ⟨f,hf⟩ := e.withScan.saved_widths hk hD
  refine ⟨fun u => f (r.promote.tuple u),?_⟩
  intro x hx hw t ht hl
  have h := hf _ (r.promote.accepted hx) (r.witnesses hw) _
    (Flow.Tree.positive_map r.promote.tuple ht) hl
  rw [r.ranks] at h
  exact h

end Retained
end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
