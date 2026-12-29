/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReaders
public import IntervalSums.GramInterpretMixture
public import IntervalSums.GramInterpretRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Feasibility and the two decoding criteria for the assembled tests

Only the second comparison remains as a hypothesis on the objective.
For feasibility we need the gates to have binary weights, without
any condition on the chosen proxy or on the quality of the gates.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Finset Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    {P : Instance n A S I Z} {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (hk : Full.cap m ≤ k)
    [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') k)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "match₀" => d.matches ε q hn he he'
local notation "t₀" => d.coords_eq ε q match₀ hμ
local notation "Tuple" => TurnRead.Choice P V₀ k
local notation "R₀" => legalRanks (k := k) P V₀

omit [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') k)] in
private theorem score_eq :
    score (k := k) d ε q hn he he' weighted m M =
      fun z => Literal.output F₀ z (d.coords ε q weighted ((F₀).level z)) M m := by
  funext z
  rw [score, withData_eq]

include hk

section Feasible
variable (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) ≤ 1)

local notation "sample" => TurnRead.pick P V₀ k hε hε'

theorem localFeasible (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple)
    (hg : ∀ v w, Flow.TreeGram.Bits (g v w).read)
    (x : AcceptedWord P) (j : FullColumn Q ⊕ Extra m M P V₀ μ hμ weighted) :
    0 ≤ ∑ i, ShiftRows.weights (V₀).H x i *
      ((localTests d ε q hn he he' hμ weighted Q g j).read.value (sample (x,i)) : ℝ) := by
  rw [localTests_eq]
  cases j with
  | inl j => exact sum_nonneg fun i _ =>
      mul_nonneg (ShiftRows.nonneg _ _ _) (fullMain_nonneg Q g hg (sample (x,i)) j)
  | inr j =>
    exact localExtra_nonneg P V₀ μ hμ weighted m M F₀ (d.level ε q)
      d.endpoints (d.coords ε q weighted) (t₀ weighted) (d.level_eq ε q match₀)
      d.endpoints_eq hk hε hε' x j

theorem codedFeasible (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple)
    (hg : ∀ v w t e, Flow.TreeGram.Bits (g v w t e).read)
    (x : AcceptedWord P) (j : CodedColumn Q ⊕ CompressedExtra P V₀ μ hμ m M) :
    0 ≤ ∑ i, ShiftRows.weights (V₀).H x i *
      ((codedTests d ε q hn he he' hμ Q g j).read.value (sample (x,i)) : ℝ) := by
  rw [codedTests_eq]
  cases j with
  | inl j => exact sum_nonneg fun i _ =>
      mul_nonneg (ShiftRows.nonneg _ _ _) (codedMain_nonneg Q g hg (sample (x,i)) j)
  | inr j =>
    exact codedExtra_nonneg P V₀ μ hμ m M F₀ (d.level ε q)
      d.endpoints (d.coords ε q false) (t₀ false) (d.level_eq ε q match₀)
      d.endpoints_eq hk hε hε' x j

end Feasible

variable [Fintype (Legal (TurnRead.base P (d.model ε q hn he he') k))]
    [Fintype Z] [DecidableEq A] (p : Mixed.Exponent) (hμ' : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hprec : 96192 ≤ (2:ℝ)^m * (ε : ℝ))

include hμ' hs hprec

theorem localRound (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple)
    (h₂ : LocalSecond P V₀ μ hμ weighted m M (fullMain Q g) p) :
    Grammar.Round (localTests d ε q hn he he' hμ weighted Q g)
      (score d ε q hn he he' weighted m M) (Full.cap m) μ p ε := by
  rw [localTests_eq,score_eq]
  exact local_round P V₀ μ hμ weighted m M (fullMain Q g) p F₀ (d.level ε q)
    d.endpoints (d.coords ε q weighted) (t₀ weighted) (d.level_eq ε q match₀)
    d.endpoints_eq hk hμ' hs hprec h₂

theorem codedRound (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (h₂ : CodedSecond P V₀ μ hμ m M (codedMain Q g) p) :
    Grammar.Round (codedTests d ε q hn he he' hμ Q g)
      (score d ε q hn he he' false m M) (Full.cap m) μ p ε := by
  rw [codedTests_eq,score_eq]
  exact coded_round P V₀ μ hμ m M (codedMain Q g) p F₀ (d.level ε q)
    d.endpoints (d.coords ε q false) (t₀ false) (d.level_eq ε q match₀)
    d.endpoints_eq hk hμ' hs hprec hn hu hm h₂

end
end IntervalSums.TurnRead.Physical.Build.Closed
