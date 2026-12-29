/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalPayment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The remaining score estimate in each branch of the rational printer

Only negative mixtures need this hypothesis. The choice of an
experiment can depend on the objective, and in the compressed case
on the cover seed. No extra tests are requested of the LP.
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

local notation "X₀" => legalRanks (k := k) P V
local notation "α" => Mixed.alpha (fun z => (P.addr z).index)
local notation "D₀" => heights P V μ hμ false
local notation "gate" => Position.localGate (Position.ordinary T)
local notation "probe" => Position.codedGate (Position.compressed T M)
local notation "ordinary" => fullMain (m := m) (M := M) (FramePlan.direct T) (gate)
local notation "small" => codedMain (m := m) (FramePlan.coded T M) (probe)

def OrdinaryScores (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j) : Prop :=
  ∀ s (h : Admissible (k := k) P V m (ordinary) s) (w : Z → ℝ), (∃ ω, s ω < 0) →
    ∃ (D Y : Type) (_ : Fintype D) (_ : Fintype Y)
      (e : PacketExperiment (k := k) P V μ hμ weighted hn m M D Y),
      ScoreEstimate h w e.withScan.withKeys.plan
        (ordinary_records P V μ hμ weighted hn m M e.verify e.search T hk ht)
        e.withScan.withKeys.seed (rankValue P V μ hμ weighted (α w))

def CompressedScores (ht : ∀ h j, (T h j : ℝ) = (D₀).T h j) : Prop :=
  ∀ s (h : Admissible (k := k) P V m (small) s) (w : Z → ℝ) (b : Site.CoverSeed n m),
    SeedBounds P V μ hμ m M X₀ s w b → (∃ ω, s ω < 0) →
    ∃ (D Y : Type) (_ : Fintype D) (_ : Fintype Y)
      (e : PacketExperiment (k := k) P V μ hμ (.coded (Site.rule D₀ (α w) b)) hn m M D Y),
      ScoreEstimate h w e.withScan.withKeys.plan
        (compressed_records P V μ hμ hn m M e.verify e.search T hk (α w) b ht)
        e.withScan.withKeys.seed (codedValue P V μ hμ (α w) b)

theorem ordinary_of_scores (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (hmem : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (hs : OrdinaryScores (k := k) P V μ hμ weighted hn m M T hk ht) :
    OrdinaryPackets (k := k) P V μ hμ weighted hn m M T hk ht := by
  intro s h w hneg
  obtain ⟨D,Y,iD,iY,e,he⟩ := hs s h w hneg
  exact ⟨e.withScan.withKeys.plan,e.ordinary_payment h w hmem hD _ he⟩

theorem compressed_of_scores (ht : ∀ h j, (T h j : ℝ) = (D₀).T h j)
    (hmem : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (hs : CompressedScores (k := k) P V μ hμ hn m M T hk ht) :
    CompressedPackets (k := k) P V μ hμ hn m M T hk ht := by
  intro s h w b hb hneg
  obtain ⟨D,Y,iD,iY,e,he⟩ := hs s h w b hb hneg
  exact ⟨e.withScan.withKeys.plan,e.compressed_payment h w b hmem hD _ he⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
