/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common linear formulation with an explicit row count

The letter marginals and the scores are free output variables.
There is one nonnegativity inequality for each auxiliary variable.
The affine system uses at most one more equation than the number of
auxiliary and output variables combined.
-/
namespace IntervalSums
open Classical Mixed
noncomputable section

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype Z] (P : Instance n A S I Z)

/-- A matrix description with an inequality budget, independent of all objectives. -/
def JointLP (μ : I → ℝ) (p : Exponent) (ε B : ℝ) : Prop :=
  ∃ (C : Type) (_inst : Fintype C),
    (Fintype.card C : ℝ) ≤ B ∧
    ∃ (row : Signed.Fields C (Signed.axes n A Z) → Signed.Fields C (Signed.axes n A Z) → ℝ)
      (K : Set (((Fin n × A) → ℝ) × (Z → ℝ))),
      Approx (fun z => (P.addr z).index) μ p ε (jointHull P) K ∧
      ∀ e v, (e,v) ∈ K ↔ ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, Signed.pack 1 w (Sum.elim e v) j * row i j = 0

end
end IntervalSums
