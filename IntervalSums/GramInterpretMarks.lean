/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMixed
public import IntervalSums.PacketSignedBudget
public import IntervalSums.PacketSignedSlack
public import IntervalSums.PacketChargeSplit
public import IntervalSums.TurnPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing sampled ordinary scores to raw scores

The shift inequalities suffice to pay for all realized sites, even
when the rank law does not come from uniform shifts of a single word.
The remaining condition on the sampled seeds concerns their mark
searches at those sites.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable section

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (K : Law Ω) (R : Ω → RankData n V.H) (hn : K.Normal)
    (hs : Certification.Shifts (K.map R) m)

include hn hs

theorem site_budget (D : Heights n I V.H) (M : ℕ) (α : I → ℝ) :
    K.avg (fun x => ∑ G : Site n V.H m, G.budget (R x) D M α) ≤
      36 / (2:ℝ)^m * Grid.total α := by
  have he (j : I × Bool) : K.avg (fun x => granted (R x) D M j m) ≤ 18 / (2:ℝ)^m := by
    refine le_trans (b := K.avg (fun x => anchorCost (R x) D j m / 18))
      (K.avg_mono (fun _ _ => granted_le ..)) ?_
    have ht : ∑ i, K.weight i = 1 := by simpa [Law.Normal,Law.avg] using hn
    have hc := mean_penalty K.weight _ (q := (2:ℝ)^m) (by positivity) ht
      (hs _ (D.levels.height_le j.1) (anchorPos D j))
    simp only [Law.avg,← mul_div_assoc,← sum_div]
    exact (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring)
  simp_rw [budget_split m M P V D]
  rw [K.avg_weighted_sum univ (fun j : I × Bool => |α j.1|)
    (fun j x => granted (R x) D M j m)]
  refine le_trans (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (he j) (abs_nonneg _))) ?_
  rw [Fintype.sum_prod_type,Grid.total,mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [Fintype.sum_bool]
  ring

variable [Fintype Z] (w : Z → ℝ)

theorem physical_fee :
    K.avg (fun x => ∑ z, |w z| * (fee P V (R x) z m / 18)) ≤
      18 / (2:ℝ)^m * IntervalSums.mass w := by
  have ht := Certification.penalty_avg (heights P V (fun _ => 0) (fun _ => le_rfl) false)
    (K.map R) P hn hs w
  rw [Law.map_avg] at ht
  have hu := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1/2)
  refine le_trans ?_ (hu.trans_eq (by unfold IntervalSums.mass; ring))
  rw [← Law.avg_scale]
  apply le_of_eq
  apply congrArg K.avg
  funext x
  simp only [fee,RankData.penalty,IntervalSums.budget,← mul_div_assoc,← sum_div,heights]
  ring

variable (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (seed : Ω → PhysicalSeeds m M)

local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w
local notation "D₀" => heights P V μ hμ weighted

def searches (x : Ω) : ℝ :=
  ∑ z, |w z| * ∑ b, charge P V μ hμ weighted α₀ (R x) (seed x) z b

theorem local_diff
    (hmk : K.avg (searches P V R w μ hμ weighted seed) ≤
      4 * K.avg (fun x => ∑ G : Site n V.H m, G.budget (R x) D₀ M α₀)) :
    |K.avg (fun x => ∑ z, w z * rankValue P V μ hμ weighted α₀ (R x) (seed x) z) -
     K.avg (fun x => ∑ z, w z * rawPayoff P V μ hμ weighted m M (R x) z
       (rankSelection P V μ hμ weighted m M (R x) z))| ≤
      162 / (2:ℝ)^m * IntervalSums.mass w := by
  have hg := hmk.trans (mul_le_mul_of_nonneg_left (site_budget P V K R hn hs D₀ M α₀)
    (by norm_num))
  have ha (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
    simp [Mixed.alpha,sum_filter]
  rw [mass_total P w α₀ ha] at hg
  have hh := add_le_add (physical_fee P V K R hn hs w) hg
  rw [abs_sub_comm,← Law.avg_sub]
  refine (K.abs_avg_le _).trans (le_trans ?_ (hh.trans_eq (by unfold IntervalSums.mass; ring)))
  rw [← Law.avg_add]
  refine K.avg_mono (fun i _ => ?_)
  rw [← sum_sub_distrib,searches,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (diff_le ..) (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Build
