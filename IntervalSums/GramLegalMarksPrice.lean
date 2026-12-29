/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksPool
public import IntervalSums.GramLegalMarks
public import IntervalSums.GramPacketPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Mark search bounds for the projected packet sampler

For seed choices correlated with the ranks we use the pooled
renewal identity at one mark. With a fresh independent seed the
bound holds unconditionally for every packet law.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

section

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (K : Law Ω) (R : Ω → RankData n V.H)
    (w : Z → ℝ) (b : Site.CoverSeed n m) (seed : Ω → PhysicalSeeds m M)

local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w
local notation "D₀" => heights P V μ hμ false
local notation "D₁" => heights P V μ hμ (EndpointMode.coded (Site.rule D₀ α₀ b))

theorem coded_marks_pooled (hf : MarkPool.Fresh K R seed D₁) :
    K.avg (fun x => markCharges P V μ hμ α₀ b (R x) (seed x) w) ≤
      4 * K.avg (fun x => ∑ G : Site n V.H m, G.codedBudget (R x) D₀ α₀ b M) := by
  have ha (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
    simp [Mixed.alpha,sum_filter]
  refine le_trans ?_ ((MarkPool.pooled_charge K R seed D₁ α₀ hf).trans_eq ?_)
  · exact K.avg_mono fun j _ => markCharges_le P V μ hμ α₀ b _ _ w ha
  apply congrArg (4 * ·)
  apply K.avg_congr
  intro j _
  refine sum_congr rfl fun G _ => ?_
  exact (Direct.site_budget P V μ hμ α₀ b G (R (K.draw j)) (seed (K.draw j))).symm

end
namespace Closed
open Flow.System Signed.Gram Enlarged

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT
variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype Z] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {hn : 0 < n} {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)
    (b : Site.CoverSeed n m)

local notation "trees" => fun ω : Legal (base P V k) => ω.val
local notation "X₀" => legalRanks (k := k) P V
local notation "D₀" => heights P V μ hμ false
local notation "indexAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (indexAt) w
local notation "mode" => EndpointMode.coded (Site.rule D₀ α₀ b)

variable (L : PacketPlan (k := k) P V μ hμ
    (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M)
local notation "R₀" => projectedRanks L.proj
local notation "D₁" => heights P V μ hμ mode

variable (ho : ∀ j, Observable (measurements P V B) (fun ω =>
    ((legalInstall P V μ hμ (.coded (Site.rule (heights P V μ hμ false)
      (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M L.verify L.search).catalogue.layout
      (fun ω : Legal (base P V k) => ω.val)).records ω j))
local notation "K₀" => (feasible L.edges ho h).law

theorem packet_marks_seed :
    ∃ t : PhysicalSeeds m M, (K₀).avg (fun x => markCharges P V μ hμ α₀ b (R₀ x) t w) ≤
      4 * (K₀).avg (fun x => ∑ G : Site n V.H m, G.codedBudget (R₀ x) D₀ α₀ b M) :=
  coded_marks_seed P V μ hμ m M K₀ R₀ w b

theorem CodedPayment.of_fresh (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (ht : ∀ F : Fee n m, ∃ f : L.T → ℝ, ∀ x : Flow.Tree L.T, L.system.Accepted x →
      Witnessed L.draws x → x.total f = Site.tally (R₀ x) D₁ M F)
    (hf : MarkPool.Fresh K₀ R₀ seed D₁)
    (hs : |eval s (codedProxy P V μ hμ m M X₀ w b) -
      (K₀).avg (fun x => ∑ z, w z * codedValue P V μ hμ α₀ b (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    CodedPayment h w b L ho :=
  ⟨seed,ht,coded_marks_pooled P V μ hμ K₀ R₀ w b seed hf,hs⟩

end Closed
end
end IntervalSums.TurnRead.Physical.Build
