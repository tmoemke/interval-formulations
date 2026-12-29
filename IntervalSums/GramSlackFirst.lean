/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSlack
public import IntervalSums.UniformSignedFirst
public import IntervalSums.PacketSignedFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed comparisons directly on arbitrary legal rank data

There is no independence hypothesis on the signed coefficients. The
shift information needed for this comparison is precisely positivity
of the anchor and address slack columns.
-/
namespace IntervalSums.Signed.Gram.Incidence

open Classical Finset Flow Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct Upper Upper.NamedKey
  Upper.NamedKey.ExpandedPositions RankData

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] [Fintype Ω]
    (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (L : Heights n I V.H) (X : Ω → RankData n V.H) (s : Ω → ℝ)
    (ht : ∑ x, s x = 1) (hp : Positive s (fun ω => feeRow P V L M m (X ω)))

private theorem distribute {J : Type} [Fintype J] (a : J → ℝ) (f : J → Ω → ℝ)
    {c : ℝ} (hc : ∀ j, eval s (f j) ≤ c) :
    eval s (fun x => ∑ j, |a j| * f j x) ≤ c * ∑ j, |a j| := by
  simp only [eval,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mul_left_comm _ |a j|,← mul_sum]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)


include hp ht

theorem fee_estimate [Fintype Z] (w : Z → ℝ) :
    eval s (fun ω => ∑ z, |w z| * (fee P V (X ω) z m / 18)) ≤
      18 / (2:ℝ)^m * IntervalSums.mass w := by
  refine distribute s w (fun z ω => fee P V (X ω) z m / 18) ?_
  intro z
  simpa only [Signed.table,eval,feeRow,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,sub_nonneg]
    using hp (.inr z)

theorem budget_estimate (α : I → ℝ) :
    eval s (fun ω => ∑ G : Site n V.H m, G.budget (X ω) L M α) ≤
      36 / (2:ℝ)^m * Grid.total α := by
  have he (j) : eval s (fun ω => granted (X ω) L M j m) ≤ 18 / (2:ℝ)^m := by
    simpa only [Signed.table,eval,feeRow,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,sub_nonneg]
      using hp (.inl j)
  simp_rw [budget_split m M P V L]
  refine le_trans (distribute s (fun j : I × Bool => α j.1)
    (fun j ω => granted (X ω) L M j m) he) ?_
  rw [Fintype.sum_prod_type,Grid.total,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [Fintype.sum_bool]
  ring

omit hp

variable [Fintype Z] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (w : Z → ℝ) (α : I → ℝ)
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)

local notation "fresh" => Law.uniform (PhysicalSeeds m M)

include ha

theorem standard (weighted : Bool)
    (hf : Positive s (fun ω => feeRow P V (heights P V μ hμ weighted) M m (X ω)))
    (hs : Positive s (siteRecords m M (heights P V μ hμ weighted) X))
    (hc : Positive s (records m M P V μ hμ weighted X)) :
    eval s (fun ω => ∑ z, w z * (rawPayoff P V μ hμ weighted m M (X ω) z
      (rankSelection P V μ hμ weighted m M (X ω) z) -
      (fresh).avg (fun b => rankValue P V μ hμ weighted α (X ω) b z))) ≤
      162 / (2:ℝ)^m * IntervalSums.mass w := by
  refine (signed_total P V μ hμ weighted α X s hc w).trans ?_
  have h₁ := charges_bound P V μ hμ weighted M X α w s hs ha
  have h₂ := budget_estimate m M P V _ X s ht hf α
  have h₃ := fee_estimate m M P V _ X s ht hf w
  have hw (ω : Ω) :=
    Law.avg_weighted_sum (fresh) univ (fun z => |w z|)
      (fun z u => ∑ b, charge P V μ hμ weighted α (X ω) u z b)
  simp_rw [hw] at h₁
  rw [mass_total P w α ha] at h₂

  simp only [Signed.eval,mul_add,sum_add_distrib]
  refine (add_le_add h₃ (h₁.trans (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 4)))).trans_eq ?_
  unfold IntervalSums.mass
  ring

local notation "D₀" => heights P V μ hμ false

theorem coded (hf : Positive s (fun ω => feeRow P V D₀ M m (X ω)))
    (hc : Positive s (Site.coverRows m D₀ X))
    (hs : Positive s (siteRecords m M D₀ X))
    (hk : Positive s (pairRecords m M P V μ hμ X))
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ b : Site.CoverSeed n m,
      eval s (fun ω => ∑ G : Site n V.H m, if G.Realized (X ω)
        then G.codedLoss D₀ α b M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval s (fun ω => ∑ G : Site n V.H m, G.codedBudget (X ω) D₀ α b M) ≤
        516 / (2:ℝ)^m * Grid.total α ∧
      eval s (fun ω => ∑ z, w z * (rawPayoff P V μ hμ false m M (X ω) z
        (rankSelection P V μ hμ false m M (X ω) z) -
        (fresh).avg (fun seed => codedValue P V μ hμ α b (X ω) seed z))) ≤
        2562 / (2:ℝ)^m * IntervalSums.mass w := by

  obtain ⟨b,hl⟩ := Site.signed_coded_loss m M D₀ α X s ht hc rfl hn hu hm
  have hb := (Site.signed_codedBudget_le D₀ α b M X s hc rfl hn hu hm).trans
    (add_le_add (budget_estimate m M P V _ X s ht hf α) hl)
  rw [show 36 / (2:ℝ)^m * Grid.total α + 480 / (2:ℝ)^m * Grid.total α =
    516 / (2:ℝ)^m * Grid.total α by ring] at hb
  refine ⟨b,hl,hb,(signed_coded_total P V μ hμ α b M X s w hk).trans ?_⟩
  have he := (signed_selection_le P V μ hμ α b M w X s hn hu hm ha
    (fun G => hc (.inl G)) (coded_candidates_nonneg P V μ hμ α b M X s hk)).trans hl
  have h₁ := fee_estimate m M P V _ X s ht hf w
  refine (add_le_add (add_le_add h₁ he) ((coded_charges_bound P V μ hμ M α b w X s hs ha).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)))).trans_eq ?_
  rw [mass_total P w α ha]
  unfold IntervalSums.mass
  ring

end IntervalSums.Signed.Gram.Incidence
