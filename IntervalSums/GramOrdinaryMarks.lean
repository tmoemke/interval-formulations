/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksPool
public import IntervalSums.GramPacketPrice
public import IntervalSums.PacketSignedSitesSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordinary mark searches on a sampled rank vector

Each realized site uses the same policy for its pair and its
delivered addresses. The latter incur at most the risk of that pair.
Renewing a single mark in the pooled law then pays for all searches.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option quotPrecheck false

noncomputable section

section

attribute [local instance] Policy.fin

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (K : Law Ω)
    (R : Ω → RankData n V.H) (w : Z → ℝ) (seed : Ω → PhysicalSeeds m M)

local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w
local notation "D₀" => heights P V μ hμ weighted

variable (G : Site n V.H m) (x : Ω)

local notation "pairAt" => G.pair M R x (seed x)
local notation "policyAt" => G.policy D₀ M α₀

private theorem ordinary_policy (hr : G.Realized (R x)) :
    (pairAt).search D₀ G.h.val G.d G.dir α₀ = policyAt := by
  unfold Site.policy
  rw [G.cells_eq (R x) D₀ M hr]
  rfl

private theorem ordinary_budget :
    G.budget (R x) D₀ M α₀ =
      if G.Realized (R x) then MarkPool.mass D₀ α₀ (MarkPool.group G) pairAt else 0 := by
  unfold Site.budget
  split
  · rename_i hr
    change _ = (pairAt).budget D₀ G.h.val G.d G.dir α₀ / (2:ℝ)^(m-G.d.val/2)
    rw [PairSample.budget,ordinary_policy P V μ hμ weighted R w seed G x hr]
  rfl

private theorem ordinary_risk :
    G.payment D₀ M R α₀ (Direct.test P V μ hμ weighted M G w) x (seed x) ≤
      if G.Realized (R x) then MarkPool.risk D₀ α₀ (MarkPool.group G) pairAt else 0 := by
  have ha (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
    simp [Mixed.alpha,sum_filter]
  rw [Site.payment]
  split
  · rename_i hr
    change _ ≤ 2 / (2:ℝ)^(m-G.d.val/2) * (pairAt).loss D₀ G.h.val G.d G.dir α₀
    rw [PairSample.loss,ordinary_policy P V μ hμ weighted R w seed G x hr]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    exact Direct.test_le P V μ hμ weighted M G α₀ w ha _ _
  exact le_rfl

theorem ordinary_marks_pooled (hf : MarkPool.Fresh K R seed D₀) :
    K.avg (searches P V R w μ hμ weighted seed) ≤
      4 * K.avg (fun x => ∑ G : Site n V.H m, G.budget (R x) D₀ M α₀) := by
  refine le_trans ?_ ((MarkPool.pooled_charge K R seed D₀ α₀ hf).trans_eq ?_)
  · refine K.avg_mono fun j _ => ?_
    unfold searches
    rw [← payments_sum P V μ hμ weighted M R α₀ w (seed (K.draw j)) (K.draw j)]
    exact sum_le_sum fun G _ => ordinary_risk P V μ hμ weighted R w seed G _
  apply congrArg (4 * ·)
  apply K.avg_congr
  intro j _
  exact sum_congr rfl fun G _ => (ordinary_budget P V μ hμ weighted R w seed G _).symm

end
namespace Closed
open Flow.System Signed.Gram Enlarged

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT
variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype Z] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {weighted : Bool}
    {hn : 0 < n} {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)
    (L : PacketPlan (k := k) P V μ hμ weighted hn m M)
    (ho : ∀ j, Observable (measurements P V B) (fun ω =>
      ((legalInstall P V μ hμ weighted hn m M L.verify L.search).catalogue.layout
        (fun ω : Legal (base P V k) => ω.val)).records ω j))

local notation "K₀" => (feasible L.edges ho h).law
local notation "R₀" => projectedRanks L.proj
local notation "X₀" => legalRanks (k := k) P V
local notation "D₀" => heights P V μ hμ weighted
local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w

theorem LocalPayment.of_fresh (hk : Full.cap m ≤ k) (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (hf : MarkPool.Fresh K₀ R₀ seed D₀)
    (hs : |eval s (localProxy P V μ hμ weighted m M X₀ w) -
      (K₀).avg (fun x => ∑ z, w z * rankValue P V μ hμ weighted α₀ (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    LocalPayment h w L ho := by
  have hr := projective L.edges ho h
  have hd := local_diff P V K₀ R₀ hr.normal (hr.rank_shifts h hk) w μ hμ weighted seed
    (ordinary_marks_pooled P V μ hμ weighted K₀ R₀ w seed hf)
  exact (abs_sub_le ..).trans ((add_le_add hs hd).trans_eq (by ring))

end Closed
end
end IntervalSums.TurnRead.Physical.Build
