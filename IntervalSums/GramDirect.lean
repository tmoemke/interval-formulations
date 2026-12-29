/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramColumn
public import IntervalSums.GramRawReader
public import IntervalSums.GramOutputValue
public import IntervalSums.GramOutputSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address columns on the turn grammar

The tag indicator gates the product of the two raw records. Each
factor addresses the source using its own physical endpoint.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (R : Ω → RankData n V.H)
    (z : Z) (seed : PhysicalSeeds m M) (τ : Tag n m) (b : Bool)
    (e : PairRows M P V μ hμ weighted z τ)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "E₀" => heights P V μ hμ weighted
local notation "u₀" => endpointCut P z
local notation "key₀" => key m M P V μ hμ weighted z R
local notation "srcAt" => fun a => source P V μ hμ weighted seed z a τ R

noncomputable section

variable {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} {w : Z → ℝ}
    (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℚ)
    {y : Flow.Tree (Decor P X δ V.H D (TurnRead.rules k))} (ω : Ω)
    (hx : (Decorated.grammar P X δ V.H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = (R ω).r i)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i) (hm : m ≤ k) (hk : Full.cap m ≤ k)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)

def direct : Test Tuple :=
  (indicator F z T M τ).both (pair fun a =>
    Raw.readerBelow ((E₀).T h₀) (u₀ a) h₀ 0 0 (seed (offset P V z a τ)) (e a))

include hx hr ht hm hk in
theorem direct_value :
    ((direct P V μ hμ weighted z seed τ e F T).eval y : ℝ) =
      records m M P V μ hμ weighted R ω ⟨z,seed,τ,e⟩ := by
  refine column_value P V μ hμ weighted R z seed τ e y ω _ _
    (indicator_value P V μ hμ weighted (R ω) z hx hr T M τ ht hm hk F) ?_
  intro h a
  exact Raw.readerAt_value ((E₀).T h₀) (u₀ a) h₀ ((srcAt) a) ⟨ω,h⟩ (e a) hx hr
    (Nat.le_succ_of_le ((Scale.levels P V).height_le (P.addr z).index))
    ((Nat.sub_le _ _).trans hm) (source_positions P V μ hμ weighted R z seed τ a ⟨ω,h⟩)

include ht in
theorem direct_states (hn : 0 < n) :
    (direct P V μ hμ weighted z seed τ e F T : Test Tuple).states ≤
      readerLimit n m * (2^(6*2^m+12) * 2^(6*2^m+12)) := by
  rw [direct,Test.states_both,pair,Test.states_both]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (Raw.readerBelow_states ..) (Raw.readerBelow_states ..))
  unfold indicator
  rw [F.level_eq]
  exact reader_states _ _ _ _ _ _ E₀ ht hn

end
end IntervalSums.Signed.Gram.Literal

