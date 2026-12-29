/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPairIdentity
public import IntervalSums.GramPairValue
public import IntervalSums.GramJointSites
public import IntervalSums.GramOutputSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The compressed pair columns
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z Ω J : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : Ω → RankData n V.H)
    (z : Z) (seed : PhysicalSeeds m M) (τ : PairTag n V.H m) (b : Bool)
    (e : PairSlice M P V μ hμ z τ)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "E₀" => heights P V μ hμ false
local notation "u₀" => endpointCut P z
local notation "key₀" => pairKey m M P V μ hμ R z

noncomputable section

variable {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} (T : ℕ → ℚ)
    {y : Flow.Tree (Decor P X δ V.H D (TurnRead.rules k))} (ω : Ω)
    (hx : (Decorated.grammar P X δ V.H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = (R ω).r i)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ false).T
      (RankData.level P (Scale.levels P V) z) i) (hm : m ≤ k) (hk : Full.cap m ≤ k)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)
local notation "t₀" => Address.cut (P.addr z)

def compressed : Test Tuple :=
  (pairReader t₀ h₀ u₀ T M τ).both (joint E₀ seed (pairSites P V z τ e.1) e.2)

theorem compressed_signs :
    Signs (compressed P V μ hμ z seed τ e T : Test Tuple) :=
  Signs.both (pairReader_signs ..) (joint_signs ..)

include hx hr ht hm hk in
theorem compressed_value :
    ((compressed P V μ hμ z seed τ e T).eval y : ℝ) =
      pairRecords m M P V μ hμ R ω ⟨z,seed,τ,e⟩ := by
  have ha : (pairReader t₀ h₀ u₀ T M τ).eval y = if key₀ ω = τ then 1 else 0 :=
    pairReader_value P V μ hμ (R ω) z hx hr T M τ ht hm hk
  rw [compressed,Test.eval_both]
  refine pair_formula P V μ hμ R z seed τ e ω _ _ ha ?_
  intro h
  have he := joint_value E₀ (fun i : {j // key₀ j = τ} => R i.val) seed
    (pairSites P V z τ e.1) (pairSites_realized P V μ hμ R z τ e.1)
    ⟨ω,h⟩ e.2 hx hr hm
  exact he

end
end IntervalSums.Signed.Gram.Literal

