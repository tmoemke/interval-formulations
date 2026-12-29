/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An objective-independent signed budget

The two types of slack below are averaged over the shifts before
imposing nonnegativity. There is one column per anchor and one per
address. The objective enters only as coefficients in their sum.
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

theorem budget_split (R : RankData n V.H) (α : I → ℝ) :
    (∑ G : Site n V.H m, G.budget R D M α) =
      ∑ j : I × Bool, |α j.1| * granted R D M j m := by
  unfold granted
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (I × Bool)))]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : G.Realized R
  · rw [Site.budget,if_pos hg,Grid.total,sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold Site.unitCost Site.grant Site.policy
    simp only [Heights.policy_weight,Heights.certifiedWeight,and_iff_right hg]
    split <;> simp [*,div_eq_mul_inv]
  · simp [Site.budget,Site.unitCost,Site.grant,hg]

theorem penalty_upper (x : AcceptedWord P) (h : ℕ) (u : Fin (n+1)) :
    average w₀ (fun ω => Shift.penalty V.H h (Full.cap m) ((ranksAt ω).r u) (2^m)) x ≤
      324 / (2:ℝ)^m := by
  let f (i : ℕ) := Shift.penalty V.H h (Full.cap m) ((Scale.ranks P V x.val).r u + i) (2^m)
  change (∑ i : Fin (2^V.H), ((2:ℝ)^V.H)⁻¹ * f i.val) ≤ _
  rw [← mul_sum,Fin.sum_univ_eq_sum_range f,inv_mul_le_iff₀ (by positivity)]
  exact Shift.sum_penalty_le _ _ _ _ (by positivity)

def shiftSlack (x : AcceptedWord P) : (I × Bool) ⊕ Z → ℝ
  | .inl j => 18 / (2:ℝ)^m - average w₀ (fun ω => granted (ranksAt ω) D M j m) x
  | .inr z => 18 / (2:ℝ)^m - average w₀ (fun ω => fee P V (ranksAt ω) z m / 18) x

theorem shiftSlack_nonneg (x : AcceptedWord P) (c : (I × Bool) ⊕ Z) :
    0 ≤ shiftSlack m M P V D x c := by
  cases c with
  | inl j =>
    apply sub_nonneg.mpr
    refine le_trans (b := average w₀ (fun ω => anchorCost (ranksAt ω) D j m / 18) x)
      (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (granted_le _ _ _ _ _) (ShiftRows.nonneg _ _ _)) ?_
    have he := penalty_upper m P V x (D.levels.height j.1) (anchorPos D j)
    unfold average anchorCost
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    exact (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring)
  | inr z =>
    apply sub_nonneg.mpr
    have he := penalty_upper m P V x (RankData.level P (Scale.levels P V) z) (P.addr z).cut
    unfold average fee
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    exact (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Direct
