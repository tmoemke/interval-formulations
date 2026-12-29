/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPacketBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local sufficient conditions for both packet comparisons

Each proof uses the same seed for the additive score and the mark
observations. The second branch also needs the widths of the two arms
to be recoverable from the enlarged labels.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype Z]  {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)
    (b : Site.CoverSeed n m) {p : Mixed.Exponent}

local notation "trees" => fun ω : Legal (base P V k) => ω.val
local notation "X₀" => legalRanks (k := k) P V
local notation "D₀" => heights P V μ hμ false
local notation "indexAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (indexAt) w
local notation "mode" => EndpointMode.coded (Site.rule D₀ α₀ b)

section Ordinary

variable (L : PacketPlan (k := k) P V μ hμ weighted hn m M)
local notation "layout" =>
  (legalInstall P V μ hμ weighted hn m M L.verify L.search).catalogue.layout trees


theorem LocalPayment.of_balances
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (hb : PacketPlan.Balances h w L ho seed (fun R t => ∑ z, w z * rankValue P V μ hμ weighted α₀ R t z)) :
    LocalPayment h w L ho := by
  obtain ⟨hf,hs⟩ := L.balanced_score h w ho seed _ hk hb
  exact LocalPayment.of_fresh h w L ho hk seed hf hs

end Ordinary

section Compressed

variable (L : PacketPlan (k := k) P V μ hμ
    (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M)
local notation "layout" => (legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout trees
local notation "R₀" => projectedRanks L.proj
local notation "D₁" => heights P V μ hμ mode


theorem CodedPayment.of_balances
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hw : L.HasWidths) (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (hb : PacketPlan.Balances h w L ho seed (fun R t => ∑ z, w z * codedValue P V μ hμ α₀ b R t z)) :
    CodedPayment h w b L ho := by
  obtain ⟨hf,hs⟩ := L.balanced_score h w ho seed _ hk hb
  exact CodedPayment.of_fresh_widths h w b L ho hk hw seed hf hs

end Compressed
end
end IntervalSums.TurnRead.Physical.Build.Closed
