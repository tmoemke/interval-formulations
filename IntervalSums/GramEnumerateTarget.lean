/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Target bound for full-record proposal and comparison counts
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def direct (a e : ℕ) (p : Exponent) (n : ℕ) (Q : ℝ)
    {S A I Z : Type} [Fintype I] [Fintype Z] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) :=
  localWork (height a Q) (moment p n Q) P V μ hμ weighted +
    FramePlan.proposals (height a Q) (moment p n Q) e

def compressed (a e : ℕ) (n : ℕ) (Q : ℝ)
    {S A I Z : Type} [Fintype I] [Fintype Z] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :=
  codedWork (height a Q) (moment .infty n Q) P V μ hμ +
    FramePlan.proposals (height a Q) (moment .infty n Q) e

theorem direct_bound (a e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card Z ≤ N →
      0 < ε → 1/ε ≤ Q → 1 ≤ Q → beta p n Q ≤ Real.sqrt Q →
      (charge (direct a e p n Q P V μ hμ weighted):ℝ) ≤
        (2:ℝ)^(C*(Q*rate p n Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := local_room a
  refine ⟨(3*(301+1004*e)+1)*C,?_⟩
  intro p n N Q ε S A I Z _ _ P V μ hμ weighted hn hN hi hz he hε hQ hb
  obtain ⟨u,hu,R⟩ := hC p n N Q hn hN hQ hb
  exact absorb (hn.trans hN) _ hu (R.with_frame e
    (R.localWork_bound (by omega) hN P V μ hμ weighted hi hz he hε))

theorem compressed_bound (a e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card Z ≤ N →
      0 < ε → 1/ε ≤ Q → 1 ≤ Q → logTwo (2*Q) ≤ 3 * rate p n Q →
      (charge (compressed a e n Q P V μ hμ):ℝ) ≤
        (2:ℝ)^(C*(Q*rate p n Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := coded_room a
  refine ⟨(3*(301+1004*e)+1)*C,?_⟩
  intro p n N Q ε S A I Z _ _ P V μ hμ hn hN hi hz he hε hQ hb
  obtain ⟨u,hu,R⟩ := hC p n N Q hn hN hQ hb
  exact absorb (hn.trans hN) _ hu (R.with_frame e
    (R.codedWork_bound (by omega) hN P V μ hμ hi hz he hε))

end
end IntervalSums.Signed.Gram.Candidates
