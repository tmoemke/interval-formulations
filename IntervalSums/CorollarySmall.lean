/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryJoint
public import IntervalSums.TheoremOne

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unconditional joint LP bounds in the small-parameter regime

The prescribed-cut and query-count forms do not require a fixed
choice of scale reduction as input.
-/
namespace IntervalSums.Corollary
open Classical Upper Lower Mixed TurnRead.Physical
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem prescribed_small :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      ∀ B : Finset (Fin (n+1)), (∀ i, (P.query i).a ∈ B ∧ (P.query i).b ∈ B) →
      beta p B.card Q ≤ Real.sqrt Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p B.card Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := small
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ B hb
  obtain ⟨V⟩ := Scale.reduce P (by omega) he he'
  exact hC p n B.card N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ
    (HeightCap.prescribed _ _ B hb)

theorem query_count_small :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p (min (n+1) (2 * Fintype.card I)) Q ≤ Real.sqrt Q →
      JointLP P μ p ε
        ((2:ℝ)^(C * (Q * rate p (min (n+1) (2 * Fintype.card I)) Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := small
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ
  obtain ⟨V⟩ := Scale.reduce P (by omega) he he'
  exact hC p n _ N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ
    (HeightCap.automatic _ _)

theorem arbitrary_length_small :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * freeRate p Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := TheoremOne.small
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ hb
  obtain ⟨F,inst,hf,hr⟩ := hC p n N Q ε S A I Z P he he' μ hμ ht hn hN hi hs ha hz hq hQ hb
  refine ⟨F,inst,hf.trans ?_,hr⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small_rate hQ hb)
        (zero_le_one.trans hQ)) (Nat.cast_nonneg _))) (by positivity)

end
end IntervalSums.Corollary
