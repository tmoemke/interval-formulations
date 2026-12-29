/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact cancellation of the copying error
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
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "sideAt" => sideLaw P V μ hμ weighted hn weight
local notation "keepAt" => packetKeep (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)

local notation "selectAt" => packetSelector (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)
variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) ×
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z))

local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sides" => sideAt c.1 (c.2.2.1,c.2.1) r
local notation "K" => Lengths.Chosen res r.val.1.val r.val.2.2.val
local notation "J" => Child res r.val.1.val r.val.2.2.val
local notation "slotsAt" => Place res r.val.1.val r.val.2.2.val


def copyGap (W : ℝ) (pay : slotsAt → ℝ) (t : savedTuple) :=
  W * ((sides).avg (fun a => (Law.uniform (J a)).avg (fun i => pay ⟨a,i⟩)) -
    (Law.uniform K).avg (fun i => pay (selectAt c r t i)))

local notation "gapAt" => copyGap (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r (D := D)

theorem packet_copy {U : Type} [Fintype U] [DecidableEq U]
    {G : Flow.System U (savedTuple)} {ρ : U → ℝ} (p : Legal (TurnRead.base P V k) → ℝ)
    (H : G.Feasible ρ (signedTuples (T := savedTuple) p jointAt))
    (hp : 0 < push keepAt (signedTuples (T := savedTuple) p jointAt) (c,tags))
    (hv : Picked P V k c.1)
    (hr : r.val.1.val < common (distances P V m c.1) (level P V c.1) r.val)
    (W : ℝ) (pay : slotsAt → ℝ) :
    Flow.Sample.Copy (fiber H keepAt (c,tags)) (gapAt W pay) := by
  letI : Nonempty K := ⟨⟨0,Lengths.copied hr _⟩⟩
  have hn' := sideLaw_normal P V μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1) hv r
  exact Signed.copy (I := K) (T := savedTuple) p jointAt keepAt (c,tags) H J sides hn' (selectAt c r)
    W pay (gapAt W pay) hp
    (packet_fixed (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r tags)
    (fun _ _ _ => rfl)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
