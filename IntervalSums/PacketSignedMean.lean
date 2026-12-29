/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed averaging of the objective-independent charges
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]



variable (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (D : Heights n I V.H)

local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H

variable [Fintype A] (s : AcceptedWord P → ℝ)
    (ht : ∑ x, s x = 1) (hp : Positive s (shiftSlack m M P V D))

local notation "p₀" => spread w₀ s
include hp ht

private theorem slack_bound (c : (I × Bool) ⊕ Z) (f : Samples P V → ℝ)
    (he : ∀ x, shiftSlack m M P V D x c = 18 / (2:ℝ)^m - average w₀ f x) :
    eval p₀ f ≤ 18 / (2:ℝ)^m := by
  have hh := hp c
  simp only [Signed.table,eval,he,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,sub_nonneg] at hh
  rw [spread_eval]
  exact hh

omit hp ht in
private theorem distribute {Ω J : Type} [Fintype Ω] [Fintype J] (p : Ω → ℝ)
    (a : J → ℝ) (f : J → Ω → ℝ) {c : ℝ} (hc : ∀ j, eval p (f j) ≤ c) :
    eval p (fun x => ∑ j, |a j| * f j x) ≤ c * ∑ j, |a j| := by
  simp only [eval,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mul_left_comm _ |a j|,← mul_sum]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)

theorem signed_fee [Fintype Z] (w : Z → ℝ) :
    eval p₀ (fun ω => ∑ z, |w z| * (fee P V (ranksAt ω) z m / 18)) ≤
      18 / (2:ℝ)^m * IntervalSums.mass w := by
  refine distribute p₀ w (fun z ω => fee P V (ranksAt ω) z m / 18) ?_
  exact fun z => slack_bound m M P V D s ht hp (.inr z) _ (fun _ => rfl)

theorem signed_budget (α : I → ℝ) :
    eval p₀ (fun ω => ∑ G : Site n V.H m, G.budget (ranksAt ω) D M α) ≤
      36 / (2:ℝ)^m * Grid.total α := by
  simp_rw [budget_split m M P V D]
  refine le_trans (distribute p₀ (fun j : I × Bool => α j.1)
    (fun j ω => granted (ranksAt ω) D M j m)
    (fun j => slack_bound m M P V D s ht hp (.inl j) _ (fun _ => rfl))) ?_
  rw [Fintype.sum_prod_type,Grid.total,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [Fintype.sum_bool]
  ring

end
end IntervalSums.TurnRead.Physical.Direct
