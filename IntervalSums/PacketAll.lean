/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing the precision for arbitrary lengths

The first height is seventeen bits above the requested accuracy.
All parameter choices are independent of the objective.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem precision_at {ε Q : ℝ} (he : 0 < ε) (hq : 1/ε ≤ Q) (hQ : 1 ≤ Q) :
    96192 ≤ (2:ℝ)^(Upper.height 17 Q) * ε := by
  have hc := (Upper.height_bounds 17 hQ).1
  have h := (div_le_iff₀ he).mp hq
  have hl := mul_le_mul_of_nonneg_right hc he.le
  rw [mul_assoc] at hl
  linarith

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype S] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 < μ i)
    (hn : 0 < n) (p : Exponent) (Q : ℝ)

local notation "nonnegAt" => fun i => le_of_lt (hμ i)
local notation "caseAt" => weightedCase p n Q
local notation "m₀" => Upper.height 17 Q
local notation "M₀" => moment p n Q
local notation "colsAt" => JointColumns P V hε hε' μ (nonnegAt) caseAt hn m₀ M₀
local notation "setAt" => jointRegion P V hε hε' μ (nonnegAt) caseAt hn m₀ M₀

theorem all_lengths_approx (hs : ∑ i, μ i = 1) (hq : 1/ε ≤ Q) (hQ : 1 ≤ Q) :
    Approx (fun z => (P.addr z).index) μ p ε (jointHull P) setAt := by
  have h := zero_lt_one.trans_le hQ
  exact joint_approx P V hε hε' μ (nonnegAt) caseAt hn m₀ M₀ hμ hs
    (lt_of_lt_of_le (by decide : 0 < 2) (moment_bounds p n h).1)
    (Or.inl ⟨rfl,(weightedCase_spec p n h (cover 17 hQ)).imp
      (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)
      (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)⟩) (precision_at hε hq hQ)

end
end IntervalSums.TurnRead.Physical
