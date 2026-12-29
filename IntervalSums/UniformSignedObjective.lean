/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSignedFirst
public import IntervalSums.PacketSupplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The projected objective at a single endpoint seed

Shifts are part of the linear projection. The comparison seed is
chosen only for the supporting objective and signed input law.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable [Fintype A] [Fintype Z]
    (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (w : Z → ℝ)
    (p : AcceptedWord P → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H
local notation "p₀" => spread w₀ p
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "rawAt" => rawPayoff P V μ hμ false m M
local notation "sel" => rankSelection P V μ hμ false m M

variable (s : Site.CoverSeed n m)
local notation "pred" => codedValue P V μ hμ α s

def codedMean (x : AcceptedWord P) :=
  average w₀ (fun ω => (fresh).avg (fun b => ∑ z, w z * pred (ranksAt ω) b z)) x

def codedErrors (ω : Samples P V) :=
  ∑ z, w z * (rawAt (ranksAt ω) z (sel (ranksAt ω) z) -
    (fresh).avg (fun b => pred (ranksAt ω) b z))

local notation "Y₀" => projection m M P V μ hμ false
local notation "gapAt" => codedErrors m M P V μ hμ α w s
local notation "meanAt" => codedMean m M P V μ hμ α w s

omit [Fintype A] in
theorem average_codedErrors (x : AcceptedWord P) :
    average w₀ gapAt x = (∑ z, w z * Y₀ x z) - meanAt x := by
  unfold codedErrors codedMean projection average
  have hw (R : RankData n V.H) := Law.avg_weighted_sum (fresh) univ w (fun z b => pred R b z)
  simp_rw [hw]
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset Z))]
  apply congrArg (· - _)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coded_objective_slack (ht : ∑ x, p x = 1) {u : ℝ} (he : eval p₀ gapAt ≤ u) :
    0 ≤ eval p (fun x => meanAt x + u - ∑ z, w z * Y₀ x z) := by
  rw [spread_eval] at he
  change eval p (fun x => average w₀ gapAt x) ≤ u at he
  simp_rw [average_codedErrors m M P V μ hμ α w s] at he
  simp only [Signed.eval,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,ht,one_mul] at he ⊢
  linarith

theorem signed_coded_objective [Nonempty I] {ν : I → ℝ} {r : Mixed.Exponent} (ht : ∑ x, p x = 1)
    (hp : Positive p (shiftSlack m M P V D₀))
    (hc : Positive p₀ (Site.coverRows m D₀ ranksAt))
    (hs : Positive p₀ (siteRecords m M D₀ ranksAt))
    (hk : Positive p₀ (pairRecords m M P V μ hμ ranksAt))
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (hν : ∀ i, 0 < ν i) (hν' : ∑ i, ν i = 1) (hεm : 96192 ≤ (2:ℝ)^m * ε) :
    ∃ s : Site.CoverSeed n m,
      eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
        then G.codedLoss D₀ α s M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (ranksAt ω) D₀ α s M) ≤
        516 / (2:ℝ)^m * Grid.total α ∧
      0 ≤ eval p (fun x => codedMean m M P V μ hμ α w s x +
        ε / 2 * Mixed.dual (fun z => (P.addr z).index) ν r w -
        ∑ z, w z * projection m M P V μ hμ false x z) := by
  obtain ⟨s',hl,hb,he⟩ := signed_coded_first m M P V μ hμ α w p ht hp hc hs hk ha hn hu hm
  refine ⟨s',hl,hb,coded_objective_slack m M P V μ hμ α w p s' ht (he.trans ?_)⟩
  have hd : 2562 / (2:ℝ)^m ≤ ε / 2 := by
    field_simp
    nlinarith
  exact mul_le_mul hd (Mixed.mass_le_dual (fun z => (P.addr z).index) w hν hν' r)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((by positivity : 0 ≤ 2562 / (2:ℝ)^m).trans hd)

end
end IntervalSums.TurnRead.Physical.Direct

