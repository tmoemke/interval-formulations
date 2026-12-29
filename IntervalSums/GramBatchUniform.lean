/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBatchRate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One exponent for both branches and every frame plan
-/
namespace IntervalSums.Signed.Gram.Candidates
open Upper Mixed Lower
noncomputable section

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

def UniformBudget (e C : ℕ) : Prop :=
  ∀ (p : Exponent) (n N : ℕ) (ε : ℝ)
    (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
    (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i),
    2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
    Fintype.card A ≤ N → Fintype.card Z ≤ N → 0 < ε → ε ≤ 1 →
    (beta p n (1/ε) ≤ Real.sqrt (1/ε) → ∀ weighted,
      (localBatch P V μ hμ weighted (Labels V) (height 17 (1/ε)) (moment p n (1/ε)) e:ℝ) ≤
        bound p n N (1/ε) C) ∧
    (logTwo (2*(1/ε)) ≤ 3 * rate p n (1/ε) →
      (codedBatch P V μ hμ (Labels V) (height 17 (1/ε)) (moment .infty n (1/ε)) e:ℝ) ≤
        bound p n N (1/ε) C)

theorem uniform_budget (e : ℕ) : ∃ C, UniformBudget e C := by
  obtain ⟨c,hc⟩ := local_batch_bound e
  obtain ⟨d,hd⟩ := coded_batch_bound e
  refine ⟨max c d,?_⟩
  intro p n N ε S A I Z _ _ _ _ P V μ hμ hn hN hi hs ha hz he he'
  have hQ := (one_le_div he).mpr he'
  exact ⟨fun h w => (hc p n N ε S A I Z P V μ hμ w hn hN hi hs ha hz he he' h).trans
    (bound_mono hn hN hQ (le_max_left _ _)),
    fun h => (hd p n N ε S A I Z P V μ hμ hn hN hi hs ha hz he he' h).trans
      (bound_mono hn hN hQ (le_max_right _ _))⟩

def degree := (uniform_budget 16).choose

theorem degree_spec : UniformBudget 16 degree := (uniform_budget 16).choose_spec

end
end IntervalSums.Signed.Gram.Candidates
