/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointLPDefinition
public import IntervalSums.PacketAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The physical construction in the joint LP model
-/
namespace IntervalSums
open Classical Mixed
noncomputable section

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype Z] (P : Instance n A S I Z)

namespace TurnRead.Physical
open Upper Upper.NamedKey Upper.NamedKey.GridFit

variable [Fintype S] {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)

theorem jointLP_of_size {ν : I → ℝ} {p : Exponent} {B : ℝ}
    (hν : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hc : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hm : 96192 ≤ (2:ℝ)^m * ε)
    (hb : (Nat.card (JointColumns P V hε hε' μ hμ weighted hn m M) : ℝ) ≤ B) :
    JointLP P ν p ε B := by
  obtain ⟨row,hr⟩ := joint_linear P V hε hε' μ hμ weighted hn m M
  rw [Nat.card_eq_fintype_card] at hb
  exact ⟨_,_,hb,row,_,joint_approx P V hε hε' μ hμ weighted hn m M hν hs hM hc hm,hr⟩

end TurnRead.Physical
end
end IntervalSums

