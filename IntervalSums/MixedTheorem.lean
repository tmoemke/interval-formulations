/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedSize
public import IntervalSums.ServiceCorollary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 17 and Corollary 18 for the constructed joint recursion

The state and rule types are fixed by the graph and the common-word
construction. The only parameter chosen by existence below is a table
of two-sided reports. The graph admits all lifts when q is positive and
checks every update when q is zero.
-/
namespace IntervalSums.MixedService.Input
open MixedPivot CutPaths CutCommonWord CutCommonWord.Grammar Adaptive.Cap MixedTransfer
noncomputable section
open Classical
set_option synthInstance.maxSize 512

variable {V G I : Type} {n : ℕ} (X : Input V G I n)
  [Fintype I] (P : Config n) (B q : ℕ) (ε : ℝ) (T : Tables Unit I) (μ : I → ℝ)

abbrev recursion := joint X (selector B X P ε T) ε T q
abbrev values := out X (selector B X P ε T) ε T μ q

variable {X P B q ε T μ}

theorem realizes (hn : 0 < n) (hu : P.u = X.u) (hε : 0 < ε)
    (ht : X.Good B q ε μ T) :
    Realizes (X.problem (P.C*P.h)) (X.values P B q ε T μ)
      (X.recursion P B q ε T) μ ε q :=
  (selects hn hu).realizes hε ht

theorem rules {w} (h : Valid (X.recursion P B q ε T) w) :
    w.1.length ≤ n+n+Fintype.card I := steps_le X B P ε T q h

variable (X P) [Nonempty I]

include X in
omit [Fintype I] in
theorem positive : 0 < n := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (Nat.zero_le _).trans_lt ((X.hab i).trans_le (X.hbn i))

theorem both [Fintype V] [Fintype G] (hu : P.u = X.u) (hε : 0 < ε)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) {p : Mixed.Exponent}
    (hp : admissible p q) :
    let B := width (Fintype.card I) n q ε
    let Y := X.problem (P.C*P.h)
    ∃ T, X.Good B q ε μ T ∧
      let R := projected (X.values P B q ε T μ) (X.recursion P B q ε T) (MixedTransfer.budget ε q)
      Mixed.Covers id μ p ε (Y.hull Y.inner) R ∧
      Mixed.Covers id μ p ε R (Y.hull Y.outer) := by
  obtain ⟨T,ht⟩ := X.tables hε q (fun i => (hμ i).le) hs
  exact ⟨T,ht,(realizes X.positive hu hε ht).formulation hμ hs hε.le hp⟩

theorem penalties (hu : P.u = X.u) (hε : 0 < ε)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) :
    let B := width (Fintype.card I) n 1 ε
    let Y := X.problem (P.C*P.h)
    ∃ T, X.Good B 1 ε μ T ∧
      let J := X.recursion P B 1 ε T
      let H := total (penalized (X.values P B 1 ε T μ) μ) (A := Letter G n B)
      (∀ w, Valid J w → w.1.length ≤ n+n+Fintype.card I ∧
        ∃ y, Y.outer y ∧ H w ≤ MixedTransfer.objective Y μ y + ε/4) ∧
      (∀ y, Y.inner y → ∃ w, Valid J w ∧ MixedTransfer.objective Y μ y - 3*ε/4 ≤ H w) := by
  obtain ⟨T,ht⟩ := X.tables hε 1 hμ hs
  obtain ⟨a,b⟩ := (realizes X.positive hu hε ht).penalty hμ hs hε.le
  exact ⟨T,ht,fun w h => ⟨rules h,a w h⟩,b⟩

theorem original [Fintype V] [Fintype G] (hu : P.u = X.u) (hε : 0 < ε)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) {p : Mixed.Exponent}
    (hp : admissible p q) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → ((P.C*P.h : ℕ) : ℝ) ≤ η * X.u j) :
    let B := width (Fintype.card I) n q ε
    let Y := X.problem (P.C*P.h)
    ∃ T, X.Good B q ε μ T ∧
      let R := projected (X.values P B q ε T μ) (X.recursion P B q ε T) (MixedTransfer.budget ε q)
      (retain η '' Y.hull Y.outer ⊆ Y.hull Y.inner) ∧
      Mixed.Covers id μ p ε (Y.hull Y.inner) R ∧
      Mixed.Covers id μ p ε R (Y.hull Y.outer) := by
  obtain ⟨T,ht⟩ := X.tables hε q (fun i => (hμ i).le) hs
  exact ⟨T,ht,X.service_formulation hη hη' hd
    (realizes X.positive hu hε ht) hμ hs hε.le hp⟩

end
end IntervalSums.MixedService.Input
