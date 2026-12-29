/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGrammar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the approximation once the record tests are available

The finite index of legal trees occurs in the semantic hypotheses.
In the matrix of the resulting LP it is eliminated by the grammar
computation for each pair of tests.
-/
namespace IntervalSums.Signed.Gram.Grammar

open Finset Mixed Flow Flow.TreeGram Flow.TreeGram.Automaton

variable {n k K : ℕ} {S A I Z C : Type} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (M : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))

def project : Legal (TurnRead.base P V k) → Flow.Tree (TurnRead.Choice P V k) := Subtype.val

variable [Fintype (Legal (TurnRead.base P V k))]

local notation "pick" => TurnRead.pick P V k
local notation "cols" => entries (K := K) id M project
local notation "axes₀" => values Y project


theorem picked (hk : K ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (ω : AcceptedWord P)
    (hm : ∀ c, 0 ≤ ∑ i, ShiftRows.weights V.H ω i *
      ((M c).read.value (pick hε hε' (ω,i)) : ℝ)) :
    ∃ y, (letters ω.val,y) ∈ region cols axes₀ := by
  let f (i : Fin (2^V.H)) : Legal (TurnRead.base P V k) :=
    ⟨pick hε hε' (ω,i),(TurnRead.exact P V k hε hε' ω.property i).choose_spec.1⟩
  apply hit cols axes₀ f _ _ (ShiftRows.normal V.H ω)
  · rintro (c|⟨t,h,j⟩)
    · exact hm c
    exact shift_nonneg P V k hε hε' t h.val hk (Nat.le_of_lt_succ h.isLt) ω j
  intro i j
  change ((letter j).value (pick hε hε' (ω,i)) : ℝ) = _
  rw [letter,emissions_value,← (TurnRead.exact P V k hε hε' ω.property i).choose_spec.2.1 j,
    Decorated.total_indicator]
  congr 1
  unfold Ordinary.indicator
  apply congrArg Ordinary.emit
  funext l a
  by_cases h : l = j.1 ∧ a = j.2 <;> simp [h]


variable [Fintype A] [Fintype Z] [Nonempty I] {μ : I → ℝ} {p : Exponent} {ε' : ℝ}

def Round (K : ℕ) (μ : I → ℝ) (p : Exponent) (ε' : ℝ) : Prop :=
  ∀ s : Legal (TurnRead.base P V k) → ℝ, (∑ ω, s ω) = 1 →
    Positive s (fun ω c => ((M c).read.value ω.val : ℝ)) →
    (∀ (t : Fin (n+1)) (h : ℕ), h ≤ V.H+1 →
      ShiftInequalities s (fun ω => TurnRead.rank ω.val t) V.H h K) →
    ∀ w : Z → ℝ, ∃ u : Z → ℝ,
      (fun i => eval s (fun ω => ((letter i).value ω.val : ℝ)),u) ∈ jointHull P ∧
        ∑ z, w z * eval s (fun ω => ((Y z).read.value ω.val : ℝ)) ≤
          (∑ z, w z * u z) + ε' * dual (fun z => (P.addr z).index) μ p w

omit [Fintype A] in
theorem rounds (hk : K ≤ k) (hr : Round M Y K μ p ε') :
    Rounds cols axes₀ P p μ ε' := by
  intro s ht hp w
  have he := (positive id M project (TurnRead.carries k) hk
    (fun ω => ω.property) s ht).mp hp
  exact hr s ht he.1 he.2 w


variable [Fintype C] [DecidableEq C] [DecidableEq Z] [Fintype S]
    [Fintype (TurnRead.Choice P V k)]
    [DecidableEq (Decorated.State n V.H (Scale.digits ε) S (Fin (2^k)))]
    [DecidablePred (TurnRead.base P V k).root]

theorem compile (hk : K ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (he : 0 ≤ ε')
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hm : ∀ (ω : AcceptedWord P) c, 0 ≤ ∑ i, ShiftRows.weights V.H ω i *
      ((M c).read.value (pick hε hε' (ω,i)) : ℝ))
    (hr : Round M Y K μ p ε') {budget : ℝ}
    (hb : ((Fintype.card (Columns C n V.H K) + 2 * (Fintype.card (Columns C n V.H K)
      + (n * Fintype.card A + Fintype.card Z) + 1) : ℕ) : ℝ) ≤ budget) :
    JointLP P μ p ε' budget := by
  apply tree_jointLP (TurnRead.base P V k)
    (fun i => (tests (K := K) id M Y i).read)
    cols axes₀ (correct id M Y project) P _ hb
  exact of_rounds cols axes₀ P p hμ hs he
    (fun ω => picked M Y hk hε hε' ω (hm ω)) (rounds M Y hk hr)

end IntervalSums.Signed.Gram.Grammar
