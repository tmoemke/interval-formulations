/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformAdaptive
public import IntervalSums.UniformCount
public import IntervalSums.TheoremOne
public import IntervalSums.CorollaryJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 1 and the uniform bound

For small β the moment-dependent table uses accurate cell indices.
For large β the full physical table replaces those indices by joint
comparison records. Both branches give one LP for every objective.
-/
namespace IntervalSums.TheoremOne
open Classical Mixed Lower Upper TurnRead.Physical
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The uniform estimate, including the maximum norm. -/
theorem uniform : Corollary.Uniform := by
  obtain ⟨C,hC⟩ := uniform_count 17
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ hs h2 hnN hI hS hA hZ hq hQ
  have hn : 0 < n := by omega
  obtain ⟨V⟩ := Scale.reduce P hn he he'
  have hc := hC n N Q ε S A I Z P V he he' μ (fun i => (hμ i).le) hn
    h2 hnN hI hS hA hZ hq hQ
  have hu := weightedCase_spec .infty n (zero_lt_one.trans_le hQ) (cover 17 hQ)
  have ht := (hu.resolve_left (by simp [weightedCase])).2
  exact uniform_joint P V he he' μ (fun i => (hμ i).le) hn (height 17 Q) (moment .infty n Q)
    p hμ hs ht (by unfold height; omega) (precision_at he hq hQ) hc

private theorem withRate (R : Exponent → ℕ → ℝ → ℝ)
    (hr : ∀ p n Q, 1 ≤ Q → min (rate p n Q) (freeRate p Q) ≤ R p n Q) :
    Corollary.SizeBound R := by
  obtain ⟨C,hC⟩ := small
  obtain ⟨D,hD⟩ := uniform
  refine ⟨3*(C+D),?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ
  exact Corollary.combineAt (by omega) hQ (hr p n Q hQ)
    (hC p n N Q ε S A I Z P he he' μ hμ ht hn hN hi hs ha hz hq hQ)
    (hD p n N Q ε S A I Z P he he' μ hμ ht hn hN hi hs ha hz hq hQ)

/-- Theorem 1, with no restriction on the length or on the exponent. -/
theorem formulation : Corollary.SizeBound rate :=
  withRate rate (fun _ _ _ _ => min_le_left ..)

/-- Theorem 1 with β capped at Q. Both bounds concern the joint hull
before any objective is chosen. -/
theorem capped_formulation : Corollary.SizeBound cappedRate :=
  withRate cappedRate (fun p n _ hQ => min_rate_le_capped p n hQ)

end
end IntervalSums.TheoremOne
