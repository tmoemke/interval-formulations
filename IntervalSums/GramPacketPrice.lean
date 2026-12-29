/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPacketSampler
public import IntervalSums.GramInterpretPacket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The estimates still needed for a packet sampler

Both branches ask for a comparison of the signed proxy to the score on
the enlarged sampler. In the compressed branch one must also identify
the additive fees and bound the cost of the mark searches. These
conditions concern the packet laws. They mention no matrix entries.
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
    [Fintype Z] [Nonempty I] [DecidableEq A] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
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

def LocalPayment
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j)) : Prop :=
  |eval s (localProxy P V μ hμ weighted m M X₀ w) -
      (feasible L.edges ho h).law.avg (fun x => rawTotal P V μ hμ weighted m M (projectedRanks L.proj x) w)| ≤
    2754 / (2:ℝ)^m * IntervalSums.mass w

theorem LocalPayment.decode
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (hμ' : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hM : 0 < M) (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (paid : LocalPayment h w L ho) :
    Decoding P s (emissionsAt P V) w (localProxy P V μ hμ weighted m M X₀ w)
      (ε / 2 * Mixed.dual (indexAt) μ p w) :=
  local_decoding L.edges ho h hk μ hμ w p weighted hε hε' hn hμ' hs hM hprec hcase paid

end Ordinary

section Compressed

variable (L : PacketPlan (k := k) P V μ hμ
    (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M)
local notation "layout" => (legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout trees
local notation "R₀" => projectedRanks L.proj
local notation "D₁" => heights P V μ hμ mode

def CodedPayment
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j)) : Prop :=
  ∃ seed : Flow.Tree L.T → PhysicalSeeds m M,
    (∀ F : Fee n m, ∃ f : L.T → ℝ, ∀ x : Flow.Tree L.T, L.system.Accepted x →
      Witnessed L.draws x → x.total f = Site.tally (R₀ x) D₁ M F) ∧
    (feasible L.edges ho h).law.avg (fun x => markCharges P V μ hμ α₀ b (R₀ x) (seed x) w) ≤
      4 * (feasible L.edges ho h).law.avg (fun x => ∑ G : Site n V.H m, G.codedBudget (R₀ x) D₀ α₀ b M) ∧
    |eval s (codedProxy P V μ hμ m M X₀ w b) -
      (feasible L.edges ho h).law.avg (fun x => ∑ z, w z * codedValue P V μ hμ α₀ b (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w

theorem CodedPayment.decode
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (hμ' : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hm : 0 < m) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (hprec : 96192 ≤ (2:ℝ)^m * ε) (hb : SeedBounds P V μ hμ m M X₀ s w b)
    (paid : CodedPayment h w b L ho) :
    Decoding P s (emissionsAt P V) w (codedProxy P V μ hμ m M X₀ w b)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  obtain ⟨seed,hf,hmark,hscore⟩ := paid
  exact coded_decoding L.edges ho h hk μ hμ w b p seed hε hε' hn hμ' hs hm hu hprec hb
    hf hmark hscore

end Compressed
end
end IntervalSums.TurnRead.Physical.Build.Closed
