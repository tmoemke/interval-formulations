/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointLP
public import IntervalSums.PacketFormSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The inequality bound for one joint approximation

The constant is uniform in the exponent, the number of positions and all
input tables. We use a slightly more general precision parameter Q ≥ 1/ε.
-/

namespace IntervalSums.TheoremOne
open Classical Mixed Lower Upper TurnRead.Physical Upper.NamedKey Upper.NamedKey.GridFit
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem small :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_he : 0 < ε) (_he' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p n Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := joint_columns_bound 17
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ hs h2 hnN hI hS hA hZ hq hQ hb
  have hn : 0 < n := by omega
  have h := zero_lt_one.trans_le hQ
  obtain ⟨V⟩ := Scale.reduce P hn he he'
  have hc := hC p n N Q ε S A I Z P V he he' μ (fun i => (hμ i).le)
    (weightedCase p n Q) hn h2 hnN hI hS hA hZ hq hQ hb
  exact jointLP_of_size P V he he' μ (fun i => (hμ i).le) (weightedCase p n Q) hn
    (Upper.height 17 Q) (moment p n Q) hμ hs
    (lt_of_lt_of_le (by decide : 0 < 2) (moment_bounds p n h).1)
    (Or.inl ⟨rfl,(weightedCase_spec p n h (cover 17 hQ)).imp
      (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)
      (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)⟩) (precision_at he hq hQ) hc

end
end IntervalSums.TheoremOne

