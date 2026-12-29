/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalObservations
public import IntervalSums.GramPacketLocal
public import IntervalSums.GramPacketCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reduction to a comparison of scores

An experiment fixes local laws and their consistent edge marginals.
Retaining its header and verification scan discharges the mark and
width conditions simultaneously. What remains is to estimate one
weighted score for the resulting law.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT
variable {C : Type} [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype Z] {B : C → Test (Choice P V k)}
    {s : Legal (TurnRead.base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)

local notation "trees" => fun ω : Legal (TurnRead.base P V k) => ω.val
local notation "X₀" => legalRanks (k := k) P V
local notation "α₀" => Mixed.alpha (fun z => (P.addr z).index) w
local notation "D₀" => heights P V μ hμ false

namespace PacketExperiment

variable [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "op" => e.withScan.withKeys
local notation "plan" => (op).plan
local notation "layout" =>
  (legalInstall P V μ hμ mode hn m M (plan).verify (plan).search).catalogue.layout trees

omit [Fintype Z] in
theorem fresh_marks (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j)) :
    MarkPool.Fresh (feasible (plan).edges ho h).law (projectedRanks (plan).proj)
      (op).seed (heights P V μ hμ mode) :=
  (plan).fresh (op).seed ho h (op).uniform (e.additive_marks hk hD)

end PacketExperiment

/-- The comparison uses the same weighted value on both sides. On the
left the seed is uniform for each input tree. On the right it can be
correlated with the ranks of the sampled output. -/
def ScoreEstimate (L : PacketPlan (k := k) P V μ hμ mode hn m M)
    (ho : ∀ j, Observable (measurements P V B) (fun ω =>
      ((legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout trees).records ω j))
    (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (f : RankData n V.H → PhysicalSeeds m M → Z → ℝ) : Prop :=
  |eval s (fun ω => (Law.uniform (PhysicalSeeds m M)).avg (fun t => ∑ z, w z * f (X₀ ω) t z)) -
    (feasible L.edges ho h).law.avg (fun x => ∑ z, w z * f (projectedRanks L.proj x) (seed x) z)| ≤
      2592 / (2:ℝ)^m * IntervalSums.mass w

section Ordinary
variable {weighted : Bool} [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ weighted hn m M D Y)
local notation "op" => e.withScan.withKeys
local notation "plan" => (op).plan
local notation "layout" =>
  (legalInstall P V μ hμ weighted hn m M (plan).verify (plan).search).catalogue.layout trees

theorem PacketExperiment.ordinary_payment (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hs : ScoreEstimate h w (plan) ho (op).seed (rankValue P V μ hμ weighted α₀)) :
    LocalPayment h w (plan) ho :=
  LocalPayment.of_fresh h w (plan) ho (by omega) (op).seed (e.fresh_marks h hk hD ho) hs

end Ordinary

section Compressed
variable [Fintype D] [Fintype Y] (b : Site.CoverSeed n m)
    (e : PacketExperiment (k := k) P V μ hμ
      (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b))
      hn m M D Y)
local notation "op" => e.withScan.withKeys
local notation "plan" => (op).plan
local notation "code" => EndpointMode.coded (Site.rule D₀ α₀ b)
local notation "layout" =>
  (legalInstall P V μ hμ code hn m M (plan).verify (plan).search).catalogue.layout trees

theorem PacketExperiment.compressed_payment (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hs : ScoreEstimate h w (plan) ho (op).seed (codedValue P V μ hμ α₀ b)) :
    CodedPayment h w b (plan) ho :=
  CodedPayment.of_fresh_widths h w b (plan) ho (by omega)
    (e.withScan.saved_widths (by omega) hD) (op).seed (e.fresh_marks h hk hD ho) hs

end Compressed
end
end IntervalSums.TurnRead.Physical.Build.Closed
