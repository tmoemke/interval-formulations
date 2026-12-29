/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPacketPrice
public import IntervalSums.GramPositive
public import IntervalSums.GramInputReadersObserved

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From packet estimates to the second comparison

The two observability hypotheses used to form the enlarged law are
discharged by the concrete test tables. In particular, changing the
search policies or the seed never changes the printed LP. The empirical
law handles all nonnegative combinations directly. Only a combination
with a negative coefficient needs a packet experiment.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [Fintype Z]
    [Nonempty I] [DecidableEq A] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)
    (T : ℕ → ℕ → ℚ) (hk : Full.cap m ≤ k) (p : Mixed.Exponent)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)

local notation "X₀" => legalRanks (k := k) P V
local notation "α" => Mixed.alpha (fun z => (P.addr z).index)
local notation "D₀" => heights P V μ hμ false
local notation "gate" => Position.localGate (Position.ordinary T)
local notation "probe" => Position.codedGate (Position.compressed T M)
local notation "ordinary" => fullMain (m := m) (M := M) (FramePlan.direct T) (gate)
local notation "small" => codedMain (m := m) (FramePlan.coded T M) (probe)

def OrdinaryPackets (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j) : Prop :=
  ∀ s (h : Admissible (k := k) P V m (ordinary) s) (w : Z → ℝ),
    (∃ ω, s ω < 0) → ∃ L : PacketPlan (k := k) P V μ hμ weighted hn m M,
      LocalPayment h w L (ordinary_records P V μ hμ weighted hn m M L.verify L.search T hk ht)

def CompressedPackets (ht : ∀ h j, (T h j : ℝ) = (D₀).T h j) : Prop :=
  ∀ s (h : Admissible (k := k) P V m (small) s) (w : Z → ℝ) (b : Site.CoverSeed n m),
    SeedBounds P V μ hμ m M X₀ s w b →
    (∃ ω, s ω < 0) → ∃ L : PacketPlan (k := k) P V μ hμ (.coded (Site.rule D₀ (α w) b)) hn m M,
      CodedPayment h w b L (compressed_records P V μ hμ hn m M L.verify L.search T hk (α w) b ht)

include hε hε' hμ' hs hprec

theorem ordinary_second (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (hM : 0 < M) (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (packets : OrdinaryPackets (k := k) P V μ hμ weighted hn m M T hk ht) :
    LocalSecond (k := k) P V μ hμ weighted m M (ordinary) p := by
  intro s h w
  by_cases hp : ∀ ω, 0 ≤ s ω
  · exact h.local_nonneg hp μ hμ w p hk hε hε' hn hμ' hs hprec weighted hM hcase
  push Not at hp
  obtain ⟨L,hL⟩ := packets s h w hp
  exact LocalPayment.decode h w L _ hk hε hε' hμ' hs hM hprec hcase hL

theorem compressed_second (ht : ∀ h j, (T h j : ℝ) = (D₀).T h j)
    (hm : 0 < m) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (packets : CompressedPackets (k := k) P V μ hμ hn m M T hk ht) :
    CodedSecond (k := k) P V μ hμ m M (small) p := by
  intro s h w b hb
  by_cases hp : ∀ ω, 0 ≤ s ω
  · exact h.coded_nonneg hp μ hμ w p hk hε hε' hn hμ' hs hprec b hm hu hb
  push Not at hp
  obtain ⟨L,hL⟩ := packets s h w b hb hp
  exact CodedPayment.decode h w b L _ hk hε hε' hμ' hs hm hu hprec hb hL

end
end IntervalSums.TurnRead.Physical.Build.Closed
