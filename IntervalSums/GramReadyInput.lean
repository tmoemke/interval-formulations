/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPriceSize
public import IntervalSums.GramReadyGates
public import IntervalSums.GramReadyExtra
public import IntervalSums.GramInputReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common denominator and state budget from the input tables

The bounds use the precision of the supplied score oracle, even on
tags that never occur in any accepted tree. No enumeration of those
trees enters the choice of denominator.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {B b c n M k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] [Fintype Z] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') k)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "h₀" => d.matches ε q hn he he'
local notation "t₀" => d.coords_eq ε q h₀ hμ
local notation "m₀" => Upper.height 17 (1/(ε:ℝ))
local notation "b₀" => 2^Gram.exponent B n (Fintype.card Z) m₀ readerPower c
local notation "Tuple" => TurnRead.Choice P V₀ k

theorem local_ready (Q : FullPlan n m₀ M Tuple) (g : FullGate n m₀ M Tuple)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (a : Allowance B n (V₀).H m₀) (hg : ∀ v w, GateFit m₀ (g v w)) :
    ∃ r, Limits m₀ c r b₀ ∧
      (∀ i, Ready B readerPower r b₀ (localTests d ε q hn he he' hμ weighted Q g i)) ∧
      ∀ z, Ready B readerPower r b₀ (score (k := k) d ε q hn he he' weighted m₀ M z) := by
  simp only [score, withData_eq]
  refine ready_with_output (X := Ordinary.integerTable P V₀) (δ := (ε:ℝ)/8)
    (D := Scale.digits ε) (k := k) F₀ (d.coords ε q weighted) (heights P V₀ μ hμ weighted)
    (t₀ weighted) hn a (d.prices_oracle ε q h₀ he he' hb ho) (d.prices_bits ε q h₀ hb)
    M (localTests d ε q hn he he' hμ weighted Q g) ?_
  rw [localTests_eq]
  intro r v l i
  cases i with
  | inl i =>
    have h := hg i.1 i.2.1
    exact gated_ready a l.pos l.le i.1 (g i.1 i.2.1) (Q i.1 i.2.1) i.2.2 h.2 h.1
  | inr i =>
    exact localExtra_ready P V₀ μ hμ weighted m₀ M F₀ (d.level ε q) d.endpoints
      (d.coords ε q weighted) (t₀ weighted) hn a l i

theorem coded_ready (Q : CodedPlan n m₀ M Tuple) (g : CodedGate n m₀ Tuple)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (a : Allowance B n (V₀).H m₀) (hg : ∀ v w s e, GateFit m₀ (g v w s e)) :
    ∃ r, Limits m₀ c r b₀ ∧
      (∀ i, Ready B readerPower r b₀ (codedTests d ε q hn he he' hμ Q g i)) ∧
      ∀ z, Ready B readerPower r b₀ (score (k := k) d ε q hn he he' false m₀ M z) := by
  simp only [score, withData_eq]
  refine ready_with_output (X := Ordinary.integerTable P V₀) (δ := (ε:ℝ)/8)
    (D := Scale.digits ε) (k := k) F₀ (d.coords ε q false) (heights P V₀ μ hμ false)
    (t₀ false) hn a (d.prices_oracle ε q h₀ he he' hb ho) (d.prices_bits ε q h₀ hb)
    M (codedTests d ε q hn he he' hμ Q g) ?_
  rw [codedTests_eq]
  intro r v l i
  cases i with
  | inl i =>
    have h := hg i.2.2.1 i.2.2.2.1 i.1 i.2.1
    exact gated_ready a l.pos l.le i.2.2.1 (g i.2.2.1 i.2.2.2.1 i.1 i.2.1)
      (Q i.2.2.1 i.2.2.2.1) i.2.2.2.2 h.2 h.1
  | inr i =>
    exact codedExtra_ready P V₀ μ hμ m₀ M F₀ (d.level ε q) d.endpoints
      (d.coords ε q false) (t₀ false) hn a l i

end IntervalSums.TurnRead.Physical.Build.Closed
