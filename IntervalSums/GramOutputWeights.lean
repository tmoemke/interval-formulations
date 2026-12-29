/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramDivisor
public import IntervalSums.GramReaderSigns
public import IntervalSums.GramDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common weight bound for the direct and output coordinates
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow.TreeGram Flow.TreeGram.Automaton Enumerate TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {w : Z → ℝ} {L : Levels I H}
    (F : PriceData P L w) (z : Z) (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem price_bits {b c : ℕ} (ho : F.Oracle m b c) (hs : ∀ z, Enumerate.Bits b (F.scale z)) :
    Enumerate.Bits c (price F z τ) := by
  have hl : Raw.bands H m (F.level z) τ.2.1 τ.1 ≤ m := (min_le_left _ _).trans (Nat.sub_le _ _)
  exact Raw.reported_bits F ho hs τ.1 (Nat.pow_le_pow_right (by decide) hl) z
    τ.2.2.1.isLt.le ((Nat.div_le_self _ _).trans (τ.2.2.2.1 false).isLt.le)
      ((Nat.div_le_self _ _).trans (τ.2.2.2.1 true).isLt.le)

def prices (m : ℕ) (i : Z × Tag n m) := price F i.1 i.2

theorem output_weights [Fintype Z] {b c a : ℕ} (K : ℕ)
    (ho : F.Oracle m b c) (hs : ∀ z, Enumerate.Bits b (F.scale z))
    (ha : 2^c * divisor (prices F m) K ≤ a) :
    Weights (output F z T M m : Test Tuple).read (divisor (prices F m) K) a := by
  have hd := divisor_pos (prices F m) K
  have hb := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans ha
  unfold output Test.total test
  dsimp only
  apply Weights.join_all
  intro t
  exact Weights.sign_scale (reader_signs ..) hd hb
    ((divisor_weight (prices F m) K (fun i => price_bits F i.1 i.2 ho hs) (z,t)).mono ha)

end IntervalSums.Signed.Gram.Literal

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

theorem direct_signs :
    Signs (direct P V μ hμ weighted z seed τ e F T : Test Tuple) := by
  unfold direct
  apply Signs.both
  · exact reader_signs ..
  apply pair_signs
  intro a
  exact Signs.ofBits (Raw.readerBelow_bits ..)

end
end IntervalSums.Signed.Gram.Literal

