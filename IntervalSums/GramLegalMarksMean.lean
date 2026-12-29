/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarks
public import IntervalSums.GramInterpretPacket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing averaged packet scores to the physical score

When the transferred score is the average with fresh physical seeds,
the mark estimates can be used without choosing a seed function on
the enlarged grammar.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

private theorem mean_gap {Ω U : Type} (K : Law Ω) (L : Law U) (hl : L.Normal)
    (f : Ω → U → ℝ) (g c : Ω → ℝ) (h : Ω → U → ℝ)
    (he : ∀ x t, |f x t - g x| ≤ c x + h x t) :
    |K.avg (fun x => L.avg (f x)) - K.avg g| ≤ K.avg c + K.avg (fun x => L.avg (h x)) := by
  rw [← Law.avg_sub,← Law.avg_add]
  refine (K.abs_avg_le _).trans (K.avg_mono fun j _ => ?_)
  let x := K.draw j
  have hp := L.avg_mono (f := fun t => |f x t - g x|) (g := fun t => c x + h x t)
    (fun _ _ => he x _)
  have hq := (L.abs_avg_le _).trans hp
  rw [L.avg_sub,L.avg_add,L.avg_const hl,L.avg_const hl] at hq
  exact hq

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (K : Law Ω) (R : Ω → RankData n V.H) (w : Z → ℝ) (b : Site.CoverSeed n m)
    (hnorm : K.Normal) (hshift : Certification.Shifts (K.map R) m)

local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w
local notation "D₀" => heights P V μ hμ false
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "cost" => fun x => ∑ z, |w z| * (fee P V (R x) z m / 18)
local notation "loss" => fun x => ∑ G : Site n V.H m, if G.Realized (R x) then G.codedLoss D₀ α₀ b M else 0
local notation "bill" => fun x => ∑ G : Site n V.H m, G.codedBudget (R x) D₀ α₀ b M

omit [Fintype I] in
private theorem groups (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
  simp [Mixed.alpha,sum_filter]

include hnorm hshift

theorem local_mean_diff :
    |K.avg (localProxy P V μ hμ weighted m M R w) -
      K.avg (fun x => rawTotal P V μ hμ weighted m M (R x) w)| ≤
        162 / (2:ℝ)^m * IntervalSums.mass w := by
  have hg := (local_marks_avg P V μ hμ weighted m M K R w).trans (mul_le_mul_of_nonneg_left
    (site_budget P V K R hnorm hshift (heights P V μ hμ weighted) M α₀) (by norm_num))
  rw [mass_total P w α₀ (groups P w)] at hg
  have hh := add_le_add (physical_fee P V K R hnorm hshift w) hg
  refine le_trans ?_ (hh.trans_eq (by unfold IntervalSums.mass; ring))
  refine mean_gap K (fresh) (Law.uniform_normal _)
    (fun x t => ∑ z, w z * rankValue P V μ hμ weighted α₀ (R x) t z)
    (fun x => rawTotal P V μ hμ weighted m M (R x) w) (cost)
    (fun x t => searches P V R w μ hμ weighted (fun _ => t) x) ?_
  intro x t
  simp only [rawTotal,searches]
  rw [abs_sub_comm,← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (diff_le ..) (abs_nonneg _)

theorem coded_mean_diff (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (hl : K.avg (loss) ≤ 480 / (2:ℝ)^m * Grid.total α₀)
    (hc : K.avg (bill) ≤ 516 / (2:ℝ)^m * Grid.total α₀) :
    |K.avg (codedProxy P V μ hμ m M R w b) -
      K.avg (fun x => rawTotal P V μ hμ false m M (R x) w)| ≤
        2562 / (2:ℝ)^m * IntervalSums.mass w := by
  have hg := (coded_marks_avg P V μ hμ m M K R w b).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hh := add_le_add (add_le_add (physical_fee P V K R hnorm hshift w) hl) hg
  rw [mass_total P w α₀ (groups P w),← K.avg_add] at hh
  refine le_trans ?_ (hh.trans_eq (by unfold IntervalSums.mass; ring))
  exact mean_gap K (fresh) (Law.uniform_normal _)
    (fun x t => ∑ z, w z * codedValue P V μ hμ α₀ b (R x) t z)
    (fun x => rawTotal P V μ hμ false m M (R x) w) (fun x => (cost) x + (loss) x)
    (fun x t => markCharges P V μ hμ α₀ b (R x) t w)
    (fun _ _ => physical_diff_le P V μ hμ α₀ b _ _ w (groups P w) hn hu hm)

end
end IntervalSums.TurnRead.Physical.Build
