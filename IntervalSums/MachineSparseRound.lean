/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparseFirst
public import IntervalSums.MachineSparseSecond

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Decoding the complete ordinary and supplemental test families -/
namespace IntervalSums.TurnRead.Physical.Build.AnchorProof
open Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)

local notation "Ω" => Legal (base P V k)

variable [Fintype (Legal (base P V k))] (B : C → Test (Choice P V k))
variable [Fintype Z] [Nonempty I] [DecidableEq A] (p : Mixed.Exponent)

local notation "R₀" => legalRanks (k := k) P V
local notation "L₀" => emissionsAt (k := k) P V
local notation "queryAt" => fun z => (P.addr z).index

variable {v : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) v)
    (level : I → ℕ) (anchor : I × Bool → ℕ) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)
    (hl : ∀ i, level i = (Scale.levels P V).height i)
    (ha : ∀ j, anchor j = if j.2 then (P.query j.1).b.val else (P.query j.1).a.val)
    (hk : Full.cap m ≤ k) (ν : I → ℝ) (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1)
    (he : 96192 ≤ (2:ℝ)^m * ε)

local notation "Y₀" => fun z => Literal.output (X := Ordinary.integerTable P V)
  (δ := ε/8) (D := Scale.digits ε) (k := k) F z (T (F.level z)) M m

include hk

include ht in
omit [Fintype (Legal (base P V k))] [Fintype Z] [Nonempty I] [DecidableEq A] in
private theorem scores_eq :
    measurements P V (Y₀) = reported P V μ hμ weighted m M R₀ := by
  funext ω z
  exact score_value P V μ hμ weighted m M F T ht R₀ ω ω.property (fun _ => rfl) hk z

include hl ha hμ' hs he

include ht in
theorem local_round (h₂ : AnchorSecond P V μ hμ weighted m M B p ν) :
    Grammar.Round
      (Sum.elim B (localExtra P V μ hμ weighted m M F level anchor T ht))
      (Y₀) (Full.cap m) ν p ε := by
  intro s h₁ hp hshift w
  have ha₀ : Admissible P V m B s := ⟨h₁,fun c => hp (.inl c),hshift⟩
  have hrows : Positive s (localRows P V μ hμ weighted m M R₀) := by
    intro j
    have hj (ω : Ω) := localExtra_value P V μ hμ weighted m M F level anchor T ht hl ha
      R₀ ω ω.property (fun _ => rfl) hk j
    simp only [Signed.table,← hj]
    exact hp (.inr j)
  have hc := AnchorProof.localFirst P V μ hμ weighted m M R₀ s h₁ w ν p hμ' hs he hrows
  rw [← scores_eq P V μ hμ weighted m M F T ht hk] at hc
  have h := Decoding.combine P s L₀ w _ _ (h₂ s ha₀ w) _ hc
  rw [← add_mul,add_halves] at h
  exact h

end
end IntervalSums.TurnRead.Physical.Build.AnchorProof

namespace IntervalSums.TurnRead.Physical.Build.Closed.AnchorProof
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

variable [Fintype (Legal (TurnRead.base P (d.model ε q hn he he') k))]
    [Fintype Z] [DecidableEq A] (p : Mixed.Exponent) (ν : I → ℝ) (hμ' : ∀ i, 0 < ν i)
    (hs : ∑ i, ν i = 1) (hprec : 96192 ≤ (2:ℝ)^m * (ε : ℝ))

include hμ' hs hprec

theorem localRound (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple)
    (h₂ : AnchorSecond P V₀ μ hμ weighted m M (fullMain Q g) p ν) :
    Grammar.Round (localTests d ε q hn he he' hμ weighted Q g)
      (score d ε q hn he he' weighted m M) (Full.cap m) ν p ε := by
  rw [localTests_eq,score_eq]
  exact Build.AnchorProof.local_round P V₀ μ hμ weighted m M (fullMain Q g) p F₀ (d.level ε q)
    d.endpoints (d.coords ε q weighted) (t₀ weighted) (d.level_eq ε q match₀)
    d.endpoints_eq hk ν hμ' hs hprec h₂

end
end IntervalSums.TurnRead.Physical.Build.Closed.AnchorProof
