/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramChoice
public import IntervalSums.GramRawLabel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying the fields of a proposed address tag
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

include hx hr ht

theorem choice_value (hv : (actual).2.2.2.2.2 = τ.2.2.2.2.2)
    (hs : (actual).2.2.2.2.1 b = τ.2.2.2.2.1 b) (hq : (actual).2.1 = τ.2.1)
    (hk' : Full.cap m ≤ k) :
    (choiceTest t₀ h₀ (u₀ b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 τ.2.1 b (τ.1 b)).eval y =
      if sel b = τ.1 b then 1 else 0 := by
  classical
  have hp := self_value t₀ h₀ hx hr hh (u₀ b) T M _ _ D₀ ht hs hv m
  have hc := other_value t₀ h₀ hx hr hh (u₀ b) T M _ _ τ.2.1 b D₀ ht hs hv hq hk'
  rw [choiceTest,choose_eval (τ.1 b) _ _ _ _ _ hp hc,← hq]
  rfl

theorem count_value (hv : (actual).2.2.2.2.2 = τ.2.2.2.2.2)
    (hs : (actual).2.2.2.2.1 b = τ.2.2.2.2.1 b) (hq : (actual).2.1 = τ.2.1)
    (hp : sel = τ.1) (hm' : m ≤ k) :
    (rawTest (u₀ b) h₀ T M (Raw.distance V.H m h₀ τ.2.1 τ.1 b)
        (τ.2.2.2.2.1 b) τ.2.2.2.2.2 (τ.2.2.2.1 b).val).eval y =
      if (actual).2.2.2.1 b = τ.2.2.2.1 b then 1 else 0 := by
  rw [raw_value (u₀ b) h₀ hx hr hh t₀ T M _ _ _ _ D₀ ht hm' hs hv,
    Raw.distance_eq P V z,← hq,← hp]
  simp only [Fin.ext_iff]
  rfl

omit ht in
theorem label_value (hq : (actual).2.1 = τ.2.1) (hp : sel = τ.1) (hm' : m ≤ k) :
    (bucketTest t₀ h₀ (Raw.bands V.H m h₀ τ.2.1 τ.1) τ.2.2.1.val).eval y =
      if (actual).2.2.1 = τ.2.2.1 then 1 else 0 := by
  have hl : Raw.bands V.H m h₀ τ.2.1 τ.1 ≤ k :=
    (min_le_left _ _).trans ((Nat.sub_le _ _).trans hm')
  rw [bucket_value t₀ h₀ hx hr hh _ _ hl, Raw.bands_eq P V z,← hq,← hp]
  simp only [Fin.ext_iff]
  rfl

end IntervalSums.Signed.Gram.Literal

