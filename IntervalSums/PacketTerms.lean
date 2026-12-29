/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketCopy
public import IntervalSums.PacketWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Support and cancellation in the signed tuple table

A nonzero signed tuple mass needs a truthful witness, even before
assuming nonnegativity. This supplies a witness of occurrence for
each group with positive total and hence the normalized split law.
-/
namespace IntervalSums.Upper.NamedKey.Program.Plan
open Classical Finset Flow Flow.System
noncomputable section

theorem term_witness {n m P r e H : ℕ} {S A I Z J : Type} [Fintype A]
    {X : Instance n A S I Z}
    {B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J} (L : Plan X B)
    [dt : DecidableEq L.T] (p : AcceptedWord X → ℝ) (t : L.T)
    (ht : signedTuples p (L.jointLaw X B) t ≠ 0) : ∃ ω, (L.terms t).value ω ≠ 0 := by
  have hd : dt = L.eqT := Subsingleton.elim _ _
  subst dt
  by_contra! hz
  exact ht (by simp only [signedTuples,jointLaw,Law.mix_avg,L.counts,hz,mul_zero,sum_const_zero])

end
end IntervalSums.Upper.NamedKey.Program.Plan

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

local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw savedProbe
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw savedProbe
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw savedProbe
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

set_option maxHeartbeats 500000 in
theorem packet_nonzero (p : AcceptedWord P → ℝ) (t : savedTuple)
    (ht : signedTuples (T := savedTuple) p jointAt t ≠ 0) : ∃ ω, witness ω t := by
  obtain ⟨ω,hω⟩ := Program.Plan.term_witness (planAt)
    (dt := inferInstanceAs (DecidableEq (savedTuple))) p t ht
  obtain ⟨hv,b,j,hj,he⟩ :=
    (cat).noted_witness hε hε' runs views shape edgeOf edgeNormal realAt x₀ score ω t hω
  let r := (cat).annotateAt trees grammarAt runs _ ω b t.1 hv (realAt ω t.1 hv b)
  exact ⟨ω,packet_of_local P V hε hε' μ hμ weighted hn weight α hk raw probe
    ω t.1 hv b t (r.reported j hj he)⟩

private theorem has_mass {T Y : Type} [Fintype T] [DecidableEq Y] (key : T → Y)
    (b : Y) (f : T → ℝ) (hp : 0 < push key f b) :
    ∃ t, key t = b ∧ f t ≠ 0 := by
  by_contra! h
  exact hp.ne' (Finset.sum_eq_zero fun t ht => h t (Finset.mem_filter.mp ht).2)

theorem packet_picked (p : AcceptedWord P → ℝ)
    (c : location) (tags : (envAt) × (envAt))
    (h : 0 < push keepAt (signedTuples (T := savedTuple) p jointAt) (c,tags)) :
    Picked P V k hε hε' c.1 := by
  obtain ⟨t,he,hnz⟩ := has_mass keepAt (c,tags) (signedTuples (T := savedTuple) p jointAt) h
  have hs : t.2.2.2.2.location = c := congrArg Prod.fst he
  subst c
  obtain ⟨ω,hω⟩ := packet_nonzero P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score p t hnz
  exact ⟨ω,hω.occurs⟩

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

local notation "gapAt" => copyGap P V hε hε' μ hμ weighted hn weight α raw c r (D := D)

theorem packet_copy_zero {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : AcceptedWord P → ℝ)
    (H : G.Feasible ρ (signedTuples (T := savedTuple) p jointAt))
    (hp : 0 < push keepAt (signedTuples (T := savedTuple) p jointAt) (c,tags))
    (hr : r.val.1.val < common (distances P V m c.1) (level P V c.1) r.val)
    (W : ℝ) (pay : slotsAt → ℝ) :
    (fiber H keepAt (c,tags)).avg (gapAt W pay) = 0 :=
  (packet_copy P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r tags p H hp
    (packet_picked P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score p c tags hp)
    hr W pay).zero (fiber_normal H keepAt (c,tags) hp)

end
end IntervalSums.TurnRead.Physical
