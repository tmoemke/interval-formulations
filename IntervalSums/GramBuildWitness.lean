/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildSaved
public import IntervalSums.GramBuildAccess
public import IntervalSums.PacketWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a positive local realization to its packet witness
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

local notation "joint" => packetDraw (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "sides" => sideLaw P V μ hμ weighted hn weight
local notation "valuesAt" => valueLaw P V μ hμ weighted hn weight
local notation "sheet" => listSheet P V μ hμ weighted hn weight α hk

structure PacketWitness (ω : Legal (TurnRead.base P V k)) (t : fullTuple) : Prop where
  tuple : t.1 = t.2.2.2.2.tuple
  occurs : 0 < (trees ω).count t.2.2.2.2.tuple
  key : t.2.2.2.2.key = (cat).pick ω t.2.2.2.2.tuple t.2.2.2.2.seed
  truth : let p := t.2.2.2.2
    p.records = (joint p.location).truth ω p.draw
  positive : let p := t.2.2.2.2
    Drawn (Law.together ((joint p.location).draws (sides p.tuple p.context)
      (valuesAt p.tuple p.context))) p.draw
  extra : let p := t.2.2.2.2
    let a := probe p.tuple p.context p.transcript
    p.extra = a.save p.draw p.records (a.answer ω p.draw)
  port : let p := t.2.2.2.2
    ∀ i u (hi : (G₀).port p.tuple i = some u),
      (Ports.system G₀ (envAt) (saved)).port t i =
        some (u,(cat).stateNote trees G₀ ω p.seed u,
          sheet p.tuple p.context p.transcript ⟨ω,occurs⟩ i u hi p.records)

local notation "lifted" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

set_option maxHeartbeats 850000 in
theorem packet_of_local (ω : Legal (TurnRead.base P V k)) (v : Choice P V k)
    (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m M) (t : fullTuple)
    (ht : ((cat).annotated trees G₀ runs v b ((cat).pick ω v b)).Reported ω t) :
    witness ω t := by
  let j := (cat).pick ω v b
  let w : Key n m M := (j.1,b)
  let z := j.2
  let τ := (cat).portNote trees G₀ v b j
  have vp : Picked P V k v := ⟨ω,hv⟩
  change ((runAt P V μ hμ weighted hn weight α hk v w z
    (lifted v w z)).annotate τ).Reported ω t at ht
  rw [runAt,dif_pos vp] at ht
  obtain ⟨y,hy,he⟩ := Parallel.Routing.sample_reported _ _ _ _ _ _ _ _ _ _ _ ht
  subst t
  refine ⟨rfl,hv,rfl,rfl,hy,rfl,?_⟩
  intro p i u hi
  change (G₀).port v i = some u at hi
  rw [Ports.port_annotate,Parallel.Routing.port _ _ _ _ _ i u hi,Option.map_some]
  have hτ : τ i = (cat).stateNote trees G₀ ω b u := (cat).portNote_at trees G₀ hv b i u hi
  rw [hτ]
  rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
