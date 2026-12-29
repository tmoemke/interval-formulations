/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretSigned
public import IntervalSums.GramInterpretData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reduction to decoding the main columns

The hypothesis on a signed combination with mass one tests only
the main columns and the shift inequalities. The compressed version
receives the same comparison seed in both bounds and in the proxy.
No sign constraint is imposed on the coefficients of the combination.
-/
namespace IntervalSums.TurnRead.Physical.Build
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

def LocalSecond : Prop :=
  ∀ s : Ω → ℝ, Admissible P V m B s → ∀ w : Z → ℝ,
    Decoding P s L₀ w (localProxy P V μ hμ weighted m M R₀ w)
      (ε / 2 * Mixed.dual (queryAt) μ p w)

def CodedSecond : Prop :=
  ∀ s : Ω → ℝ, Admissible P V m B s → ∀ (w : Z → ℝ) (b : Site.CoverSeed n m),
    SeedBounds P V μ hμ m M R₀ s w b →
    Decoding P s L₀ w (codedProxy P V μ hμ m M R₀ w b)
      (ε / 2 * Mixed.dual (queryAt) μ p w)

variable {v : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) v)
    (level : I → ℕ) (anchor : I × Bool → ℕ) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)
    (hl : ∀ i, level i = (Scale.levels P V).height i)
    (ha : ∀ j, anchor j = if j.2 then (P.query j.1).b.val else (P.query j.1).a.val)
    (hk : Full.cap m ≤ k) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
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
theorem local_round (h₂ : LocalSecond P V μ hμ weighted m M B p) :
    Grammar.Round
      (Sum.elim B (localExtra P V μ hμ weighted m M F level anchor T ht))
      (Y₀) (Full.cap m) μ p ε := by
  intro s h₁ hp hshift w
  have ha₀ : Admissible P V m B s := ⟨h₁,fun c => hp (.inl c),hshift⟩
  have hrows : Positive s (localRows P V μ hμ weighted m M R₀) := by
    intro j
    have hj (ω : Ω) := localExtra_value P V μ hμ weighted m M F level anchor T ht hl ha
      R₀ ω ω.property (fun _ => rfl) hk j
    simp only [Signed.table,← hj]
    exact hp (.inr j)
  have hc := localFirst P V μ hμ weighted m M R₀ s h₁ w p hμ' hs he hrows
  rw [← scores_eq P V μ hμ weighted m M F T ht hk] at hc
  have h := Decoding.combine P s L₀ w _ _ (h₂ s ha₀ w) _ hc
  rw [← add_mul,add_halves] at h
  exact h

include ht' in
theorem coded_round (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (h₂ : CodedSecond P V μ hμ m M B p) :
    Grammar.Round
      (Sum.elim B (codedExtra P V μ hμ m M F level anchor T ht'))
      (Y₀) (Full.cap m) μ p ε := by
  intro s h₁ hp hshift w
  have ha₀ : Admissible P V m B s := ⟨h₁,fun c => hp (.inl c),hshift⟩
  have hrows : Positive s (codedRows P V μ hμ m M R₀) := by
    intro j
    have hj (ω : Ω) := codedExtra_value P V μ hμ m M F level anchor T ht' hl ha
      R₀ ω ω.property (fun _ => rfl) hk j
    simp only [Signed.table,← hj]
    exact hp (.inr j)
  obtain ⟨b,hb,hc⟩ := codedFirst P V μ hμ m M R₀ s h₁ w p hμ' hs he hrows hn hu hm
  rw [← scores_eq P V μ hμ false m M F T ht' hk] at hc
  have h := Decoding.combine P s L₀ w _ _ (h₂ s ha₀ w b hb) _ hc
  rw [← add_mul,add_halves] at h
  exact h

end
end IntervalSums.TurnRead.Physical.Build
