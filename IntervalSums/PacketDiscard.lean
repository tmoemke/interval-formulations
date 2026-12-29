/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProbeDiscard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Discarding records at a packet location

The location specifies the tuple, seed, header and verification transcript.
Every reserved role has an exchangeable list there, with no restriction
on its depth or on the signed mass of the location.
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

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "sourceAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := D)
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw savedProbe

set_option maxHeartbeats 600000 in
theorem packet_discard_local (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (v : Choice P V k) (vp : Picked P V k hε hε' v)
    (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b j).choices.Symmetric
      (fun t => t.2.2.2.2.location) c (sourceAt c r) := by
  let w : Key n m M := (j.1,b)
  let d := listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw j.2 vp
  let τ := (cat).portNote trees grammarAt v b j
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  by_cases e : (⟨v,b,j⟩ : location) = c
  · subst c
    exact d.sample_perm (fun _ => none)
      (sideLaw P V hε hε' μ hμ weighted hn weight v w)
      (valueLaw P V hε hε' μ hμ weighted hn weight v w)
      (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ (fun t => t.2.2.2.2.location)
      ⟨v,b,j⟩ r (sourceAt ⟨v,b,j⟩ r)
      (fun _ _ _ => rfl)
      (saveProbe_start P V hε hε' μ hμ weighted hn α raw probe v w j.2 r)
  · exact d.sample_perm_miss (fun _ => none)
      (sideLaw P V hε hε' μ hμ weighted hn weight v w)
      (valueLaw P V hε hε' μ hμ weighted hn weight v w)
      (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ (fun t => t.2.2.2.2.location)
      c (sourceAt c r) (fun _ _ _ => e)

variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

variable (c : PacketKey P V hε hε' μ hμ weighted hn α raw)
    (r : Reserved (distances P V m c.1) (level P V c.1))

theorem packet_discard_hs :
    let size := q (distances P V m c.1) (level P V c.1) r.val
    let J := Fin (slots size r.val.1.val r.val.2.2.val)
    ∀ ω (σ : Equiv.Perm J) (f : (J → Draw.PairMarked (Option Z) size r.val.2.2.val) → ℝ),
      localTotal jointAt (fun t => t.2.2.2.2.location) c (fun t => f (sourceAt c r t ∘ σ)) ω =
        localTotal jointAt (fun t => t.2.2.2.2.location) c (fun t => f (sourceAt c r t)) ω :=
  listPlan_symmetric P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
    (fun t => t.2.2.2.2.location) c (sourceAt c r)
    (packet_discard_local P V hε hε' μ hμ weighted hn weight α hk raw probe c r)

theorem packet_discard {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : AcceptedWord P → ℝ)
    (H : G.Feasible ρ (signedTuples p jointAt)) :
    Flow.Sample.Exchangeable (continued (T := savedTuple) p jointAt (fun t => t.2.2.2.2.location) c H)
      (fun x => sourceAt c r x.top) :=
  Signed.discard (T := savedTuple) p jointAt (fun t => t.2.2.2.2.location) c H (sourceAt c r)
    (packet_discard_hs P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r)

end
end IntervalSums.TurnRead.Physical
