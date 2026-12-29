/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedRealBound
public import IntervalSums.ReportRatePoly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The real-input size theorem
This packages the two inclusions and the explicit size of the very
same formulation in a single statement. The analytic input data do
not require rational encodings here.
-/
namespace IntervalSums.MixedService.Input
open MixedPivot CutPaths CutCommonWord Adaptive.Cap MixedTransfer Mixed
noncomputable section
open Classical
set_option synthInstance.maxSize 512

variable {V G I : Type} {n N : ℕ} (X : Input V G I n)
    [Fintype I] [Fintype G] [Fintype V] (P : Config n) (B q : ℕ) (ε : ℝ)
    (T : Tables Unit I) (μ : I → ℝ)

def inequalities :=
  Fintype.card (FullRule X B P ε T q) + 4*Fintype.card (FullState X B P) + 3 +
    2 * (Fintype.card (Exact G I n) + Fintype.card I)

variable {ε μ}

theorem size_best (hN : 2 ≤ N) (hn : n ≤ N)
    (hm : Fintype.card I ≤ N) (hg : Fintype.card G ≤ N) (hv : Fintype.card V ≤ N)
    (hε : 0 < ε) (h1 : ε ≤ 1) (r : Exponent) :
    let q := bestQ (Fintype.card I) n ε r
    let B := width (Fintype.card I) n q ε
    (X.inequalities P B q ε T : ℝ) ≤
      ReportRaw.bound N P (1/ε) (CutSize.factor N 1 r (1/ε)) 43 := by
  apply le_trans _ (best_rate P hN hn hm hε h1 r 43)
  apply Nat.cast_le.mpr
  rw [inequalities,show Fintype.card (Exact G I n) + Fintype.card I =
    Case.visible (Fintype.card G) (Fintype.card I) n by
      simp [Case.visible,Exact,PathCoord,Fintype.card_sum,Fintype.card_prod]]
  exact ReportRaw.polynomial hN hn hm hg hv (states_le X _ P) (rules_le X _ P ε T _)

theorem real_formulation [Nonempty I] (hN : 2 ≤ N) (hn : n ≤ N)
    (hm : Fintype.card I ≤ N) (hg : Fintype.card G ≤ N) (hv : Fintype.card V ≤ N)
    (hu : P.u = X.u) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (r : Exponent) :
    let q := bestQ (Fintype.card I) n ε r
    let B := width (Fintype.card I) n q ε
    let Y := X.problem (P.C*P.h)
    ∃ T, X.Good B q ε μ T ∧
      (X.inequalities P B q ε T : ℝ) ≤ ReportRaw.bound N P (1/ε) (CutSize.factor N 1 r (1/ε)) 43 ∧
      let R := projected (X.values P B q ε T μ) (X.recursion P B q ε T) (MixedTransfer.budget ε q)
      Covers id μ r ε (Y.hull Y.inner) R ∧ Covers id μ r ε R (Y.hull Y.outer) := by
  obtain ⟨U,ht,h⟩ := X.both P hu hε hμ hs (bestQ_allowed (Fintype.card I) n ε r)
  exact ⟨U,ht,X.size_best P U hN hn hm hg hv hε h1 r,h⟩

end
end IntervalSums.MixedService.Input
