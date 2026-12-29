/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGeoEstimate
public import IntervalSums.GramBuildPayment
public import IntervalSums.GramProof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both endpoint regimes for signed inputs

The objective determines the sampling law but does not change the
reader family. In particular no condition on the signs of the mixing
coefficients is used in the two estimates below.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Direct
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [Fintype Z]
    [Fintype S] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)
    (T : ℕ → ℕ → ℚ) (hk : Full.cap m ≤ k)

open LegalPackets

local notation "α₀" => Mixed.alpha (fun z => (P.addr z).index)
local notation "D₀" => heights P V μ hμ false

theorem ordinary_packets (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (hK : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    OrdinaryPackets (k := k) P V μ hμ weighted hn m M T hk ht := by
  letI : NeZero (Scale.digits ε) := ⟨hD.ne'⟩
  intro s h w _
  let α := α₀ w
  let pr := LegalPackets.noProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α
  let e := LegalPackets.experiment (k := k) (m := m) (M := M) P V μ hμ weighted hn w α hK pr
  let ho := ordinary_records P V μ hμ weighted hn m M e.verify e.search T hk ht
  refine ⟨e.plan,LegalPackets.ordinary_payment (M := M) h w w α hK pr hD ho ?_⟩
  exact LegalPackets.estimate (M := M) h w α hK pr ho (rankValue P V μ hμ weighted α)
    (LegalPackets.true_score_avg (k := k) (m := m) (M := M) P V μ hμ weighted hn w α hK pr)
    (fun H => H.sampled_rank_value)

theorem compressed_packets (ht : ∀ h j, (T h j : ℝ) = (D₀).T h j)
    (hK : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    CompressedPackets (k := k) P V μ hμ hn m M T hk ht := by
  letI : NeZero (Scale.digits ε) := ⟨hD.ne'⟩
  intro s h w b _ _
  let α := α₀ w
  let mode := EndpointMode.coded (Site.rule D₀ α b)
  let pr := LegalPackets.noProbe (k := k) (m := m) (M := M) P V μ hμ mode hn α
  let e := LegalPackets.experiment (k := k) (m := m) (M := M) P V μ hμ mode hn w α hK pr
  let ho := compressed_records P V μ hμ hn m M e.verify e.search T hk α b ht
  refine ⟨e.plan,LegalPackets.compressed_payment (M := M) h w b w α hK pr hD ho ?_⟩
  exact LegalPackets.estimate (M := M) h w α hK pr ho (codedValue P V μ hμ α b)
    (LegalPackets.coded_score_avg (k := k) (m := m) (M := M) P V μ hμ b hn w α hK pr)
    (fun H => H.sampled_coded)

end
end IntervalSums.TurnRead.Physical.Build.Closed
