/-
Copyright (c) 2026 Tobias Mömke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalSums.TheoremOneFormulation
public import IntervalSums.Distinct

/-!
# Approximate linear formulations for interval sums

These two results restate the proved theorems with their quantifiers
expanded. Neither proof depends on the standalone specification.
-/
@[expose] public section
noncomputable section

namespace IntervalSums
open Finset Classical Mixed Lower

namespace Palomar

/-- Theorem 1 (size). One system works for the entire joint hull. -/
theorem upper :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      JointLP P μ p ε
        ((2:ℝ) ^ (C * (Q * logTwo (2 + min (beta p n Q) Q))) * (N:ℝ)^C) :=
  TheoremOne.capped_formulation

/-- Theorem 3. Even binary counts with distinct left endpoints can require this many inequalities. -/
theorem lower :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → DistinctHard p n ε ((2:ℝ) ^ (c * t * logTwo (2 + beta p n t))) :=
  Lower.theorem_three

end Palomar
end IntervalSums
end
end
