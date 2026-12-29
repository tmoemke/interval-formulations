/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildSaved
public import IntervalSums.GramOrdinaryExperiment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The complete packet experiment on legal derivations
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

/-- An empty auxiliary probe still retains the complete sampled packet. -/
def noProbe (α : I → ℝ) :
    ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z Unit :=
  fun _ _ _ => PatternRoles.Parallel.Probe.empty _ (fun _ _ => ())

variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

/-- Generic list experiment before saving a private copy of the draw. -/
def experimentFor : PacketExperiment (k := k) P V μ hμ weighted hn m M (Sheet m Z) W where
  verify := verify P V μ hμ weighted hn α
  search := compareAt P V μ hμ weighted hn α
  run := listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
  view := listRun_view (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
  format := format P V m k
  edge := listEdge P V μ hμ weighted hn weight α
  normal := listEdge_normal P V μ hμ weighted hn weight α
  real := listRun_realize (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

/-- Save the realized paired draw at its exact catalogue key. -/
def experiment : PacketExperiment (k := k) P V μ hμ weighted hn m M (Sheet m Z)
    (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) :=
  experimentFor P V μ hμ weighted hn weight α hk
    (saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
