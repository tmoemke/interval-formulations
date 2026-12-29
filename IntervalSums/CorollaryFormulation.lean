/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TheoremOneFormulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Consequences of the uniform estimate

The bounds for prescribed endpoint sets and for arbitrary lengths now
hold simultaneously for all exponents, including infinity.
-/
namespace IntervalSums.Corollary
open Classical Upper Lower Mixed TurnRead.Physical
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem endpoints_formulation : EndpointBound rate :=
  endpoints TheoremOne.uniform

/-- Corollary 6, also capping β at Q. A bound on the union of all
endpoints implies the per-height hypothesis by HeightCap.prescribed. -/
theorem capped_endpoints_formulation : EndpointBound cappedRate :=
  endpoint_bound TheoremOne.uniform cappedRate (fun p k _ hQ => min_rate_le_capped p k hQ)

theorem prescribed_formulation :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      ∀ B : Finset (Fin (n+1)), (∀ i, (P.query i).a ∈ B ∧ (P.query i).b ∈ B) →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p B.card Q)) * (N:ℝ)^C) :=
  prescribed TheoremOne.uniform

theorem query_count_formulation :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      JointLP P μ p ε
        ((2:ℝ)^(C * (Q * rate p (min (n+1) (2 * Fintype.card I)) Q)) * (N:ℝ)^C) :=
  query_count TheoremOne.uniform

theorem arbitrary_length_formulation : SizeBound (fun p _ Q => freeRate p Q) :=
  arbitrary_length TheoremOne.uniform

end
end IntervalSums.Corollary
