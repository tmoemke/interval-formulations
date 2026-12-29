/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalDownCommon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport of descending marks across a single joined edge

Equality of the child states gives a common observation. This
determines each enabled descending slot and all its retained leaves,
even if the two endpoint witnesses are different legal trees.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged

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

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "A₀" => assignment book e.run e.view e.format e.edge e.normal e.real

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "v₀" => e.plan.proj.tuple

open Decorated RankData Comparison.Pivot.Band Anchor.Subdivision.Witness

local notation "site" => legalPlacement P V μ hμ mode hn m

theorem joined_down_edge {p v : e.plan.T} {ω ν : Ω} (hp : e.Origin p ω) (hv : e.Origin v ν)
    (i : Port) (he : e.plan.system.port p i = e.plan.system.port v .source)
    (child : (kids (v₀ p)).Has (src (v₀ v))) (hl : (src (v₀ v)).2 ≠ none) :
    e.DownEdge (v₀ v) (v₀ p) (e.seedAt v) ((book).pick ν (v₀ v) (e.seedAt v))
      ((book).pick ω (v₀ p) (e.seedAt v)) := by
  have hc : 0 < ω.val.count (v₀ p) := hp.choose
  obtain ⟨a,ha,hs⟩ := ω.property.2.child_exists hc child
  have hla : (src a).2 ≠ none := by rw [show src a = src (v₀ v) from hs]; exact hl
  refine e.down_transfer (e.legal_down ⟨ha,hla⟩ hc
    (by rw [show src a = src (v₀ v) from hs]; exact child) _) ?_
  refine e.inherit_key hp hv i he (src (v₀ v)) rfl (e.DownAgree (e.seedAt v)) ?_ ?_ ?_ ha hs
  · exact fun _ _ => ⟨rfl,⟨fun _ _ => Iff.rfl,fun _ _ => rfl⟩,
      fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  · exact fun _ _ _ _ _ _ => e.down_trans
  intro t h x y hx hy eq r z hr sr hz sz
  change src r = src (v₀ v) at sr
  change src z = src (v₀ v) at sz
  have f := e.legal_down ⟨hr,by rw [sr]; exact hl⟩ hx (by rw [sr]; exact h) (e.seedAt v)
  have g := e.legal_down ⟨hz,by rw [sz]; exact hl⟩ hy (by rw [sz]; exact h) (e.seedAt v)
  rw [eq] at f
  exact e.common_down (sz.trans sr.symm) f g

theorem joined_down {p v : e.plan.T} {ω ν : Ω} (hp : e.Origin p ω) (hv : e.Origin v ν)
    (i : Port) (he : e.plan.system.port p i = e.plan.system.port v .source)
    (child : (kids (v₀ p)).Has (src (v₀ v))) (hl : (src (v₀ v)).2 ≠ none) :
    Cuts.DownPresence (site (v₀ v)) (e.keyAt v ν) (site (v₀ p)) (e.keyAt p ω) ∧
    e.seedAt v = e.seedAt p ∧
    ∀ s, Cuts.inherited s → ∀ (hv' : Placement.enabled (e.keyAt v ν).1 s)
      (hp' : Placement.enabled (e.keyAt p ω).1 (Cuts.downParentSlot s))
      (j : Fin (perfect (m-s.2.1.val/2)).size),
      j ∈ ((routing P V (v₀ v) (e.keyAt v ν)).scope ⟨s,hv'⟩).K →
      e.downName (v₀ v) (e.seedAt v) ((book).pick ν (v₀ v) (e.seedAt v)) s hv' j =
        e.downName (v₀ p) (e.seedAt p) ((book).pick ω (v₀ p) (e.seedAt p))
          (Cuts.downParentSlot s) hp' j := by
  have h := e.joined_down_edge hp hv i he child hl
  unfold keyAt
  rw [(e.joined hp hv i he).1]
  exact ⟨h.1,rfl,h.2.2⟩

local notation "plan" => e.withKeys.plan
local notation "atTuple" => (plan).proj.tuple

theorem saved_down {x : Flow.Tree (plan).T} (hw : Witnessed (plan).draws x)
    {p v : (plan).T} (hp : 0 < x.count p) (hv : 0 < x.count v)
    (i : Port) (he : (plan).system.port p i = (plan).system.port v .source)
    (child : (kids (atTuple p)).Has (src (atTuple v))) (hl : (src (atTuple v)).2 ≠ none) :
    Cuts.DownPresence (site (atTuple v)) (e.savedKey v) (site (atTuple p)) (e.savedKey p) ∧
    (e.savedKey v).2 = (e.savedKey p).2 ∧
    ∀ s, Cuts.inherited s → Placement.enabled (e.savedKey v).1 s →
      Cuts.pathHeader (site (atTuple v)) (e.savedKey v) s =
        Cuts.pathHeader (site (atTuple p)) (e.savedKey p) (Cuts.downParentSlot s) := by
  obtain ⟨ω,h₁⟩ := e.withKeys.origin hw hp
  obtain ⟨ν,h₂⟩ := e.withKeys.origin hw hv
  have h := e.withKeys.joined_down_edge h₁ h₂ i he child hl
  rw [e.savedKey_eq h₁,e.savedKey_eq h₂]
  unfold keyAt
  rw [(e.withKeys.joined h₁ h₂ i he).1]
  exact ⟨h.1,rfl,h.2.1⟩

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
