/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildExperiment
public import IntervalSums.GramBuildWitness
public import IntervalSums.GramLegalPorts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Every positive origin of a tuple determines a single packet witness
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

local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

local notation "lifted" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "realAt" => listRun_realize (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype W]

local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

theorem experiment_witness (ω : Legal (TurnRead.base P V k)) (t : fullTuple)
    (ht : (e₀).Origin t ω) : witness ω t := by
  obtain ⟨hv,b,j,hj,he⟩ := ht
  let r := (cat).annotateAt trees G₀ runs _ ω b t.1 hv (realAt ω t.1 hv b)
  exact packet_of_local P V μ hμ weighted hn weight α hk probe
    ω t.1 hv b t (r.reported j hj he)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
