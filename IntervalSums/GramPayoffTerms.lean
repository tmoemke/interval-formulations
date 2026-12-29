/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffCopy
public import IntervalSums.GramBuildWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Support and cancellation in the signed tuple table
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

variable {D : Type}
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "keepAt" => packetKeep (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "grammarAt" => TurnRead.base P V k
local notation "savedProbe" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe
local notation "realAt" => listRun_realize (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe
local notation "drawsAt" => (cat).choices trees ((cat).annotated trees grammarAt runs)
  (Law.uniform (PhysicalSeeds m M))

theorem packet_nonzero (p : Legal (TurnRead.base P V k) → ℝ) (t : savedTuple)
    (ht : signedTuples (T := savedTuple) p jointAt t ≠ 0) : ∃ ω, witness ω t := by
  have hm : ∃ ω, 0 < Layout.Choices.mass (drawsAt) ω t := by
    by_contra! hz
    apply ht
    apply Finset.sum_eq_zero
    intro ω _
    have he := le_antisymm (hz ω) (Layout.Choices.mass_nonneg _ _ _)
    change p ω * (((planAt).edges.feasible ω).law.avg (fun x => x.count t)) = 0
    rw [(planAt).edges.counts]
    change p ω * Layout.Choices.mass (drawsAt) ω t = 0
    rw [he,mul_zero]
  obtain ⟨ω,hω⟩ := hm
  obtain ⟨hv,b,j,hj,he⟩ := Enlarged.local_witness_of_mass (planAt) ω t hω
  let r := (cat).annotateAt trees grammarAt runs _ ω b t.1 hv (realAt ω t.1 hv b)
  exact ⟨ω,packet_of_local (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    ω t.1 hv b t (r.reported j hj he)⟩

private theorem has_mass {T Y : Type} [Fintype T] [DecidableEq Y] (key : T → Y)
    (b : Y) (f : T → ℝ) (hp : 0 < push key f b) :
    ∃ t, key t = b ∧ f t ≠ 0 := by
  by_contra! h
  exact hp.ne' (Finset.sum_eq_zero fun t ht => h t (Finset.mem_filter.mp ht).2)

theorem packet_picked (p : Legal (TurnRead.base P V k) → ℝ)
    (c : location) (tags : (envAt) × (envAt))
    (h : 0 < push keepAt (signedTuples (T := savedTuple) p jointAt) (c,tags)) :
    Picked P V k c.1 := by
  obtain ⟨t,he,hnz⟩ := has_mass keepAt (c,tags) (signedTuples (T := savedTuple) p jointAt) h
  have hs : t.2.2.2.2.location = c := congrArg Prod.fst he
  subst c
  obtain ⟨ω,hω⟩ := packet_nonzero (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe p t hnz
  exact ⟨ω,hω.occurs⟩

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) ×
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z))

local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "slotsAt" => Place res r.val.1.val r.val.2.2.val


local notation "gapAt" => copyGap (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r (D := D)

theorem packet_copy_zero {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : Legal (TurnRead.base P V k) → ℝ)
    (H : G.Feasible ρ (signedTuples (T := savedTuple) p jointAt))
    (hp : 0 < push keepAt (signedTuples (T := savedTuple) p jointAt) (c,tags))
    (hr : r.val.1.val < common (distances P V m c.1) (level P V c.1) r.val)
    (W : ℝ) (pay : slotsAt → ℝ) :
    (fiber H keepAt (c,tags)).avg (gapAt W pay) = 0 :=
  (packet_copy (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r tags p H hp
    (packet_picked (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe p c tags hp)
    hr W pay).zero (fiber_normal H keepAt (c,tags) hp)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
