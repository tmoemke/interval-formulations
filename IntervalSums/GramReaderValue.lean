/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the complete address test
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

theorem tag_ext (a c : Tag n m) :
    a = c ↔ a.2.2.2.2.2 = c.2.2.2.2.2 ∧ a.2.2.2.2.1 = c.2.2.2.2.1 ∧ a.2.1 = c.2.1 ∧
      a.1 = c.1 ∧ a.2.2.1 = c.2.2.1 ∧ a.2.2.2.1 = c.2.2.2.1 := by
  refine ⟨by rintro rfl; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  rintro ⟨hv,hs,hq,hp,hl,hc⟩
  exact Prod.ext hp (Prod.ext hq (Prod.ext hl (Prod.ext hc (Prod.ext hs hv))))

include hx hr ht hm hk in
theorem reader_value :
    (reader t₀ h₀ u₀ T M τ).eval y = if actual = τ then 1 else 0 := by
  simp only [reader,tag_ext]
  refine chain y (span_value t₀ h₀ hx hr hh _) (fun hv => ?_)
  refine chain y (pair_value _ y _ _ (fun b => span_value (u₀ b) h₀ hx hr hh _))
    (fun hs => ?_)
  refine chain y (turn_value t₀ h₀ hx hr hh _ hk) (fun hq => ?_)
  refine chain y (pair_value _ y _ _ (fun b =>
    choice_value P V μ hμ weighted R z hx hr T M τ b ht hv (congrFun hs b) hq hk))
    (fun hp => ?_)
  refine chain y (label_value P V μ hμ weighted R z hx hr M τ hq hp hm) (fun _ => ?_)
  exact pair_value _ y _ _ (fun b =>
    count_value P V μ hμ weighted R z hx hr T M τ b ht hv (congrFun hs b) hq hp hm)

end IntervalSums.Signed.Gram.Literal

