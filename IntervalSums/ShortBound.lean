/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExactFlow
public import IntervalSums.CompactSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The common formulation for short words

All queries, states, letters and scores can be arbitrary. The formulation
is chosen before both the norm and the weights. The size counts one
nonnegativity row per root and per tuple, plus the address penalties.
-/
namespace IntervalSums.ExactFlow
open Compact Optimization Classical
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000
set_option exponentiation.threshold 4096

variable {n : ℕ} {A S I D : Type} [Fintype I] [Nonempty I] [Fintype D] [Fintype A] [Fintype S]
    (P : Instance n A S I D) {ε : ℝ}

theorem short_bound (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hs : (n : ℝ) ≤ 1/ε) :
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/2),
      ((((Fintype.card (FlowState P U) + Fintype.card (Tuple P U 0) + Fintype.card D) : ℕ) : ℝ) ≤
        (2:ℝ)^((sizeConstant:ℝ)/ε) *
        (sizeParameter n (Fintype.card S) (Fintype.card A) (Fintype.card I) (Fintype.card D) : ℝ)^4096) ∧
      ∀ μ : I → ℝ, (∀ i, 0 < μ i) → ∑ i, μ i = 1 → ∀ p : Mixed.Exponent,
        Mixed.Approx (fun d => (P.addr d).index) μ p ε (jointHull P) (projected P U) := by
  obtain ⟨U,_,hf⟩ := short P hn he he' (short_limit he he' hs)
  exact ⟨U,flow_size P U 0 _ he he',hf⟩

end
end IntervalSums.ExactFlow
