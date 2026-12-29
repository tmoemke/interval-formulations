/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOutput
public import IntervalSums.GramReaderValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The score automaton agrees with the raw payoff on every legal tree
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {n D k m : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (R : RankData n V.H) (z : Z)
    {X : Fin n → A → ℕ} {δ : ℝ}
    {y : Flow.Tree (Decor P X δ V.H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ V.H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i)
    (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m) (b : Bool)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i) (hm : m ≤ k) (hk : Full.cap m ≤ k)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "t₀" => Address.cut (P.addr z)
local notation "u₀" => endpointCut P z
local notation "j₀" => R.index h₀ t₀
local notation "D₀" => heights P V μ hμ weighted
local notation "actual" => tag m M P V μ hμ weighted R z
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "hh" => Nat.le_succ_of_le (Levels.height_le (Scale.levels P V) (Address.index (P.addr z)))

variable {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)

theorem price_eq :
    (price F z τ : ℝ) = evaluate P V z m τ.2.1 τ.1 τ.2.2.1.val (fun b => (τ.2.2.2.1 b).val) := by
  simp only [price,F.level_eq,Raw.bands_eq P V z,Raw.distance_eq P V z,evaluate]
  split
  · rename_i hp
    exact Raw.reported_eq F ⟨τ.1,hp⟩ _ _ _ _ _
  rename_i hp
  have he := not_not.mp hp
  rw [he]
  exact Raw.reported_none F _ _ _ _ _

include hx hr ht hm hk

theorem indicator_value :
    (indicator F z T M τ).eval y = if actual = τ then 1 else 0 := by
  have he : (fun b : Bool => cut F z (if b then 2 else 0)) = u₀ := by
    funext b
    cases b <;> rw [cut_eq] <;> rfl
  rw [indicator,he,cut_eq,F.level_eq]
  exact reader_value P V μ hμ weighted R z hx hr T M τ ht hm hk

theorem output_value :
    ((output F z T M m).eval y : ℝ) = rawPayoff P V μ hμ weighted m M R z sel := by
  simp only [output,Test.eval_total,Test.eval_times,
    indicator_value P V μ hμ weighted R z hx hr T M _ ht hm hk F, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [price_eq,raw_evaluate]
  rfl

end IntervalSums.Signed.Gram.Literal

