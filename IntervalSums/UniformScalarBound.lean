/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalarScore
public import IntervalSums.UniformScalarCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Discrepancy and nonnegative slack for a single coded address

If the choices agree we apply the common rounding bound to the exact
counts. Otherwise the diameter of the score image pays for the change.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)
    (pat : Bool → Option Bool) (b : Bool)

local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "turn" => Turns.memory (Full.cap m) j₀
local notation "sel" => rankSelection P V μ hμ false m M R z
local notation "picked" => codedSelection P V μ hμ α s M R z
local notation "endpt" => endpointCut P z b
local notation "d₀" => distance P V z m turn pat b
local notation "rawNum" => inputCount m M P V μ hμ false R z
local notation "rawVal" => rawPayoff P V μ hμ false m M R z sel
local notation "atSite" => selectedSite P V μ hμ false M R z b (m := m)

def codedBill :=
  fee P V R z m / 18 + selectionLoss P V μ hμ α s M R z +
    ∑ b, ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed

theorem coded_diff_le :
    |rawVal - codedValue P V μ hμ α s R seed z| ≤ codedBill P V μ hμ α s R seed z := by
  rw [codedValue,codedBill,selectionLoss]
  by_cases he : picked = sel
  · rw [if_pos he,add_zero,he]
    simp_rw [fun b => coded_count_charge_agree P V μ hμ α s R seed z b he.symm]
    exact coded_compare P V μ hμ α s R seed z
  rw [if_neg he]
  exact (coded_diameter P V μ hμ α s R seed z picked).trans
    ((le_add_of_nonneg_left (div_nonneg (fee_nonneg ..) (by norm_num))).trans
      (le_add_of_nonneg_right (sum_nonneg fun b _ => sum_nonneg fun G _ =>
        codedChargeAt_nonneg P V μ hμ α s R seed z b G)))

def codedSlack (w : ℝ) :=
  |w| * codedBill P V μ hμ α s R seed z -
    w * (rawVal - codedValue P V μ hμ α s R seed z)

theorem codedSlack_nonneg (w : ℝ) :
    0 ≤ codedSlack P V μ hμ α s R seed z w := by
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coded_diff_le ..) (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Direct

