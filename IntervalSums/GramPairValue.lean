/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPairTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the enlarged address test
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {n D k m : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : RankData n V.H) (z : Z)
    {X : Fin n → A → ℕ} {δ : ℝ}
    {y : Flow.Tree (Decor P X δ V.H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ V.H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i)
    (T : ℕ → ℚ) (M : ℕ) (τ : PairTag n V.H m) (b : Bool)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ false).T
      (RankData.level P (Scale.levels P V) z) i) (hm : m ≤ k) (hk : Full.cap m ≤ k)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "t₀" => Address.cut (P.addr z)
local notation "u₀" => endpointCut P z
local notation "j₀" => R.index h₀ t₀
local notation "D₀" => heights P V μ hμ false
local notation "actual" => pairTag m M P V μ hμ R z
local notation "sel" => rankSelection P V μ hμ false m M R z
local notation "hh" => Nat.le_succ_of_le (Levels.height_le (Scale.levels P V) (Address.index (P.addr z)))

include hx hr hm in
theorem buckets_value (hq : (actual).1 = τ.1) :
    (bucketsTest t₀ h₀ τ).eval y = if (actual).2.2 = τ.2.2 then 1 else 0 := by
  apply Test.all_value
  intro s
  have hl : Raw.bands V.H m h₀ τ.1.2.1 s ≤ k :=
    (min_le_left _ _).trans ((Nat.sub_le _ _).trans hm)
  rw [bucket_value t₀ h₀ hx hr hh _ _ hl, Raw.bands_eq P V z,← hq]
  simp only [Fin.ext_iff]
  rfl

include hx hr hk in
theorem options_value :
    (optionsTest t₀ h₀ τ).eval y =
      if candidates P V R m z = τ.2.1 then 1 else 0 := by
  apply pair_value
  intro b
  apply pair_value
  intro c
  exact candidate_value b c P V R z hx hr hk _

include hx hr hm hk ht in
theorem pairReader_value :
    (pairReader t₀ h₀ u₀ T M τ).eval y = if actual = τ then 1 else 0 := by
  have he : actual = τ ↔ (actual).1 = τ.1 ∧ (actual).2.1 = τ.2.1 ∧
      (actual).2.2 = τ.2.2 :=
    ⟨by rintro h; rw [h]; exact ⟨rfl,rfl,rfl⟩,
     fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
  simp only [he,pairReader]
  refine chain y (reader_value P V μ hμ false R z hx hr T M τ.1 ht hm hk) fun h => ?_
  exact chain y (options_value P V R z hx hr τ hk)
    (fun _ => buckets_value P V μ hμ R z hx hr M τ hm h)

end IntervalSums.Signed.Gram.Literal

