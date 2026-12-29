/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SampledVerifier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Source error from local verification equations

The ordinary mass at a verifying tuple is preserved by sampling.
Summing the single-mark equations on its original route recovers the
same marginal at the sources. The resulting comparison bound concerns
the actual sampled blocks, even when their distribution depends on
the seed.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Flow Decorated
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J I : Type} [Fintype J] [Fintype I] {z : J → ℕ → ℝ} {g : J → ℝ}
    (W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c)
    (hz : ∀ j, Monotone (z j)) (α r : I → ℝ)
    (σ : J → Seed U hU → ℝ)
    {n H E k : ℕ} {A S Y Z B : Type} [Fintype A] [Fintype S] [Fintype B]
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} {R : Rules B}
    (turn : B → Fin (2^k)) (h : ℕ) (T : ℕ → ℝ)

def rankTest (a h : ℕ) (i : Fin (perfect a).size) :=
  MarkRoute.threshold h a ((perfect a).orderAt 0 i + 1)


/-- Only one raw request and the corresponding ordinary tuple mass
enter these verification equations. -/
structure Routed (P : Instance n A S Y Z) (X : Fin n → A → ℕ) (δ : ℝ) (H E : ℕ) (R : Rules B) where
  tracks : MarkRoute.Tracks R turn
  mass : Seed U hU → Tuple P X δ H E R → ℝ
  name : Fin (perfect a).size → Tuple P X δ H E R → Option (Name a D f)
  location : Fin (perfect a).size → J → Tuple P X δ H E R
  single : Fin (perfect a).size → Name a D f → Number d → Seed U hU → Tuple P X δ H E R → ℝ
  verified : ∀ i t, Verifiers W hz σ i t (MarkRoute.verifies turn h (rankTest a h i))
    (fun v => T (MarkRoute.cut turn h (rankTest a h i) v)) (location i) (name i) (mass t)
  conserve : ∀ i l y t s, MarkRoute.active turn h (rankTest a h i) s →
    Conserved (grammar P X δ H E R) s (single i l y t)
  check : ∀ i l y t v, MarkRoute.verifies turn h (rankTest a h i) v →
    single i l y t v = if name i v = some l ∧
        l.readRaw c d (T (MarkRoute.cut turn h (rankTest a h i) v)) = y
      then mass t v else 0
  seed : ∀ i l y t t', (∑ v with MarkRoute.source h (src v), single i l y t v) =
    ∑ v with MarkRoute.source h (src v), single i l y t' v

variable {W hz σ turn h T} (L : Routed W hz σ turn h T P X δ H E R)

include L in
theorem Routed.recover (i : Fin (perfect a).size) (l : Name a D f) (y : Number d) (t : Seed U hU) :
    sampledMass W hz σ l i t y =
      ∑ v with MarkRoute.source h (src v), L.single i l y t v := by
  rw [MarkRoute.transport turn h (rankTest a h i) L.tracks _ (L.conserve i l y t)]
  exact (L.verified i t).raw l y _ (L.check i l y t)

include L in
theorem Routed.charge (hp : ∀ j t, 0 ≤ σ j t) (t₀ : Seed U hU)
    (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (∑ t, ∑ j, σ j t * ∑ i, mismatch α r ((W j).positions i) (answer W hz α r j t i)) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α) := by
  apply sampled_charge W hz α r σ hp t₀ hd hn
  intro l i t y
  rw [L.recover, L.recover, L.seed i l y t t₀]

end
end IntervalSums.Anchor.Subdivision.Witness
