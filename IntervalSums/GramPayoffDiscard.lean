/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffProbeDiscard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Discarding records at a packet location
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

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := D)
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe

theorem packet_discard_local (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (v : Choice P V k) (vp : Picked P V k v)
    (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b j).choices.Symmetric
      (fun t => t.2.2.2.2.location) c (sourceAt c r) := by
  let w : Key n m M := (j.1,b)
  let d := listRouting P V μ hμ weighted hn weight α hk v w j.2 vp
  let τ := (cat).portNote trees grammarAt v b j
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  by_cases e : (⟨v,b,j⟩ : location) = c
  · subst c
    exact d.sample_perm (fun _ => none)
      (sideLaw P V μ hμ weighted hn weight v w)
      (valueLaw P V μ hμ weighted hn weight v w)
      (sideLaw_normal P V μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ (fun t => t.2.2.2.2.location)
      ⟨v,b,j⟩ r (sourceAt ⟨v,b,j⟩ r)
      (fun _ _ _ => rfl)
      (saveProbe_start (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe v w j.2 r)
  · exact d.sample_perm_miss (fun _ => none)
      (sideLaw P V μ hμ weighted hn weight v w)
      (valueLaw P V μ hμ weighted hn weight v w)
      (sideLaw_normal P V μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ (fun t => t.2.2.2.2.location)
      c (sourceAt c r) (fun _ _ _ => e)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

theorem packet_discard_hs :
    let size := q (distances P V m c.1) (level P V c.1) r.val
    let J := Fin (slots size r.val.1.val r.val.2.2.val)
    ∀ ω (σ : Equiv.Perm J) (f : (J → Draw.PairMarked (Option Z) size r.val.2.2.val) → ℝ),
      localTotal (T := savedTuple) jointAt (fun t => t.2.2.2.2.location) c (fun t => f (sourceAt c r t ∘ σ)) ω =
        localTotal (T := savedTuple) jointAt (fun t => t.2.2.2.2.location) c (fun t => f (sourceAt c r t)) ω :=
  listPlan_symmetric (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe
    (fun t => t.2.2.2.2.location) c (sourceAt c r)
    (packet_discard_local (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r)

theorem packet_discard {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : Legal (TurnRead.base P V k) → ℝ)
    (H : G.Feasible ρ (signedTuples (T := savedTuple) p jointAt)) :
    Flow.Sample.Exchangeable (continued (T := savedTuple) p jointAt (fun t => t.2.2.2.2.location) c H)
      (fun x => sourceAt c r x.top) :=
  Signed.discard (T := savedTuple) p jointAt (fun t => t.2.2.2.2.location) c H (sourceAt c r)
    (packet_discard_hs (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
