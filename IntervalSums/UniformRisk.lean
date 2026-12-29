/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPaymentBound
public import IntervalSums.UniformCanonicalBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Internal mark losses on realized sites

For a fixed endpoint seed each physical site has one policy. Charging
only the queries served at the site costs at most its full risk. The
budget of the pair is exactly the mass of that same policy.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (G : Site n V.H m) (R : RankData n V.H) (seed : PhysicalSeeds m M)

local notation "D₀" => heights P V μ hμ false
local notation "D₁" => heights P V μ hμ (EndpointMode.coded (Site.rule D₀ α s))
local notation "atPair" => Site.pair G M (fun _ : Unit => R) () seed
local notation "testAt" => Site.codedPolicy G D₀ α s M
local notation "depth" => (m - Fin.val (Site.d G)/2)

theorem site_search (hr : G.Realized R) :
    (atPair).search D₁ G.h.val G.d G.dir α = testAt := by
  rw [PairSample.search,coded_pair_policy,Site.codedPolicy,Site.codedCells,G.view_eq R D₀ M hr]
  rfl

theorem site_budget :
    G.codedBudget R D₀ α s M =
      if G.Realized R then (atPair).budget D₁ G.h.val G.d G.dir α / (2:ℝ)^depth else 0 := by
  unfold Site.codedBudget
  split
  · rename_i h
    rw [PairSample.budget,site_search _ _ _ _ _ _ _ _ _ h]
  rfl

variable [Fintype Z] (w : Z → ℝ) (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)

include ha in
theorem site_risk :
    (∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G R z b α s seed) ≤
      if G.Realized R then 2 / (2:ℝ)^depth *
        (atPair).loss D₁ G.h.val G.d G.dir α else 0 := by
  rw [← coded_site_payment P V μ hμ M G α s w (fun _ : Unit => R) () seed,Site.paymentFor]
  split
  · rename_i h
    rw [PairSample.loss,site_search _ _ _ _ _ _ _ _ _ h,PairSample.origin,coded_origin]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    exact codedTest_le P V μ hμ M G α s w ha _ _
  exact le_rfl

def markCharges :=
  ∑ z, |w z| * ∑ b, ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed

include ha in
theorem markCharges_le :
    markCharges P V μ hμ α s R seed w ≤
      ∑ G : Site n V.H m, if G.Realized R then 2 / (2:ℝ)^(m-G.d.val/2) *
        (G.pair M (fun _ : Unit => R) () seed).loss D₁ G.h.val G.d G.dir α else 0 := by
  unfold markCharges
  simp_rw [fun z => sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Site n V.H m)))
    (f := fun b G => codedChargeAt P V μ hμ M G R z b α s seed)]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun G _ => ?_
  simpa only [mul_sum] using site_risk P V μ hμ α s G R seed w ha

end
end IntervalSums.TurnRead.Physical.Direct
