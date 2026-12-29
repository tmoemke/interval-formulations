/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAugmented
public import IntervalSums.PacketEstimateHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common approximation with supplemental inequalities

The same fixed set of columns is used for every objective. The
word-to-score inclusion follows from rounding and extremality
of the truthful letter coordinates.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Signed Mixed
noncomputable section

set_option synthInstance.maxSize 4096

variable {n m P r e H : ℕ} {S A I D J E : Type} [Fintype A] [Fintype D]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)
    (F : AcceptedWord X → E → ℝ)


variable [Fintype I] [Nonempty I] {μ : I → ℝ} (p : Exponent) {ε : ℝ}

theorem augmented_approximation (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hF : ∀ ω c, 0 ≤ F ω c)
    (hl : ∀ w : D → ℝ, ∃ (L : Plan X B) (u v : ℝ), L.AugmentedEstimate X B a h Y F w u v ∧
      u+v ≤ ε * dual (fun d => (X.addr d).index) μ p w) :
    Approx (fun d => (X.addr d).index) μ p ε (jointHull X)
      (region X (augmentedRecords X B a h F) Y) :=
  of_rounds X _ Y p hμ hs he (augmented_nonneg X B a h F hF)
    (augmented_rounds X B a h Y F p hF hl)

end
end IntervalSums.Upper.NamedKey.Program
