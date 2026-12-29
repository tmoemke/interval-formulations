/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRankRaw
public import IntervalSums.UniformRankMasks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical raw payoff compared with the checked ranks

The shift charge pays for a low-resolution mask or the rounding of
both anchor arguments. The proof uses no packet or endpoint mode.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : RankData n V.H) (z : Z)
local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ false m M R z

local notation "turn" => Turns.memory (Full.cap m) j₀
local notation "raw" => rawPayoff P V μ hμ false m M R z sel

private theorem score_limit (F : Score) {x y x' y' : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1) :
    |F.eval x y - F.eval x' y'| ≤ 1 := by
  apply (F.lip hx hy hx' hy').trans
  rw [max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith [hx.1,hx'.2],by linarith [hx'.1,hx.2]⟩,
    ⟨by linarith [hy.1,hy'.2],by linarith [hy'.1,hy.2]⟩⟩

theorem physical_check (hn : 0 < n) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    |R.checked P (Scale.levels P V) z - raw| ≤ fee P V R z m / 9 := by
  by_cases hc : fee P V R z m < 36
  · have ha := physical_accurate P V μ hμ R z hn hp hc
    let L := Scale.levels P V
    unfold rawPayoff
    split
    · rename_i h
      let p : Pattern := ⟨sel,h⟩
      let l := Cuts.requestBands V.H m h₀ j₀ p
      have hh (b : Bool) := physical_label P V μ hμ R z hn hp b
        (Cuts.requestDistance V.H m h₀ j₀ p b) l (Cuts.request_upper ..)
      have he (b : Bool) := Target.argument_read L (P.addr z).index p b
        (Nat.two_pow_pos l) (ha b)
      dsimp only
      rw [hh false,hh true]
      apply le_trans _ (show 4 / (↑(2 ^ l : ℕ) : ℝ) ≤ fee P V R z m / 9 from by
        have hq : 2 / (2:ℝ)^l ≤ fee P V R z m / 18 := bands_le_fee P V R z sel
        rw [Nat.cast_pow,Nat.cast_ofNat]
        rw [div_eq_mul_inv] at hq ⊢
        linarith only [hq])
      exact ((P.addr z).score.lip (clip_mem _) (clip_mem _)
        (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)).trans
        (max_le (he false) (he true))
    rename_i h
    have hs := not_not.mp h
    simp only [hs,Target.Accurate] at ha
    have he : R.checked P L z = (P.addr z).score.eval 1 1 :=
      congrArg₂ (P.addr z).score.eval
        (Full.far (L.pos _) (L.upper _) (ha false)) (Full.far (L.pos _) (L.upper _) (ha true))
    rw [he,sub_self,abs_zero]
    exact div_nonneg (fee_nonneg ..) (by norm_num)
  apply le_trans _ (show 1 ≤ fee P V R z m / 9 from by linarith)
  unfold rawPayoff
  split
  · exact score_limit (P.addr z).score (clip_mem _) (clip_mem _)
      (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)
  exact score_limit (P.addr z).score (clip_mem _) (clip_mem _)
    ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩

theorem physical_check_weighted [Fintype Z] (hn : 0 < n) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (w : Z → ℝ) :
    |(∑ y, w y * R.checked P (Scale.levels P V) y) -
      (∑ y, w y * rawPayoff P V μ hμ false m M R y
        (rankSelection P V μ hμ false m M R y))| ≤
      R.penalty P (Scale.levels P V) w m / 9 := by
  rw [← sum_sub_distrib,RankData.penalty,budget,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (physical_check P V μ hμ R y hn hp) (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Direct
