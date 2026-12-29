/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport of a saved arm through the enlarged grammar

The parent witness contains a child at the same state as the actual
child, possibly with a different tuple. First compare the two child
keys at their shared state. Then move to the parent within its own
witness. This recovers the scale pair, the cells and the active slots
simultaneously.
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

open Decorated RankData

local notation "site" => legalPlacement P V μ hμ mode hn m

def keyAt (t : e.plan.T) (ω : Ω) : Key n m M :=
  ((site (v₀ t)).choose M ω,e.seedAt t)

def ArmEdge (v p : Tuple) (w j : Key n m M) : Prop :=
  Cuts.ArmPresence (childBit P V v) (site v) w (site p) j ∧
  ∀ s, Cuts.beforeMeeting s → Placement.enabled w.1 s →
    Cuts.pathScales (site v) w s = Cuts.pathScales (site p) j (Cuts.upSlot s)

theorem joined_arm (hk : 0 < k) {p v : e.plan.T} {ω ν : Ω} (hp : e.Origin p ω) (hv : e.Origin v ν)
    (i : Port) (he : e.plan.system.port p i = e.plan.system.port v .source)
    (child : (kids (v₀ p)).Has (src (v₀ v))) (hl : (src (v₀ v)).2 ≠ none) :
    ArmEdge (μ := μ) (hμ := hμ) (mode := mode) (hn := hn) (v₀ v) (v₀ p)
      (e.keyAt v ν) (e.keyAt p ω) := by
  have hc : 0 < ω.val.count (v₀ p) := hp.choose
  obtain ⟨a,ha,hs⟩ := ω.property.2.child_exists hc child
  let b := e.seedAt v
  let R := fun t (j : (book).Key t b) u (l : (book).Key u b) =>
    AgreeArm (μ := μ) (hμ := hμ) (mode := mode) (hn := hn) t (j.1,b) u (l.1,b)
  have hh : R a ((book).pick ω a b) (v₀ v) ((book).pick ν (v₀ v) b) := by
    refine e.inherit_key hp hv i he (src (v₀ v)) rfl R ?_ ?_ ?_ ha hs
    · exact fun _ _ => ⟨⟨fun _ _ => Iff.rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
    · intro t j u l z c h g
      exact ⟨⟨fun s ht => (h.1.enabled s ht).trans (g.1.enabled s ht),
        fun s ht => (h.1.cells s ht).trans (g.1.cells s ht)⟩,
        fun s ht hr => (h.2 s ht hr).trans (g.2 s ht ((h.1.enabled s ht).mp hr))⟩
    · intro t h x y hx hy eq r z hr sr hz sz
      have hkey : ((book).pick x t b).1 = ((book).pick y t b).1 := congrArg (fun a : (book).Key t b => a.1) eq
      exact common_arm hk ⟨hr,by change (src r).2 ≠ none; rw [show src r = src (v₀ v) from sr]; exact hl⟩
        hx hz hy (by rw [show src r = src (v₀ v) from sr]; exact h)
        (sz.trans sr.symm) (_,b) (((book).pick x t b).1,b) (_,b) rfl rfl rfl hkey
  have hla : (src a).2 ≠ none := by rw [show src a = src (v₀ v) from hs]; exact hl
  obtain ⟨h₁,h₂⟩ := legal_arm hk ⟨ha,hla⟩ hc (by rw [show src a = src (v₀ v) from hs]; exact child)
    (((book).pick ω a b).1,b) (e.keyAt p ω) rfl rfl
  have hb : childBit P V a = childBit P V (v₀ v) := by
    rw [childBit,childBit,show src a = src (v₀ v) from hs]
  rw [hb] at h₁
  exact ⟨⟨fun s ht => (hh.1.enabled s ht).symm.trans (h₁.parent s ht),
    fun s ht => (hh.1.cells s ht).symm.trans (h₁.cells s ht)⟩,
    fun s ht h => (hh.2 s ht ((hh.1.enabled s ht).mpr h)).symm.trans
      (h₂ s ht ((hh.1.enabled s ht).mpr h))⟩

local notation "plan" => e.withKeys.plan
local notation "atTuple" => (plan).proj.tuple

theorem savedKey_eq {t : (plan).T} {ω : Ω} (ht : e.withKeys.Origin t ω) :
    e.savedKey t = e.withKeys.keyAt t ω := by
  obtain ⟨hv,b,j,hj,he⟩ := ht
  apply Prod.ext
  · exact congrArg (fun y => (e.savedKey y).1) he.symm
  · exact (congrArg (fun y => (e.savedKey y).2) he.symm).trans
      (congrArg e.withKeys.seedAt he)

theorem saved_arm (hk : 0 < k) {x : Flow.Tree (plan).T} (hw : Witnessed (plan).draws x)
    {p v : (plan).T} (hp : 0 < x.count p) (hv : 0 < x.count v)
    (i : Port) (he : (plan).system.port p i = (plan).system.port v .source)
    (child : (kids (atTuple p)).Has (src (atTuple v))) (hl : (src (atTuple v)).2 ≠ none) :
    ArmEdge (μ := μ) (hμ := hμ) (mode := mode) (hn := hn) (atTuple v) (atTuple p)
      (e.savedKey v) (e.savedKey p) := by
  obtain ⟨ω,h₁⟩ := e.withKeys.origin hw hp
  obtain ⟨ν,h₂⟩ := e.withKeys.origin hw hv
  rw [e.savedKey_eq h₁,e.savedKey_eq h₂]
  exact e.withKeys.joined_arm hk h₁ h₂ i he child hl

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
