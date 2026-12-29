/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedNumbers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A nonnegative signed-comparison slack at an address

All data except the two proxy counts come from a small tag independent
of the objective. Equal tags and equal outputs therefore give equal slack.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (α : I → ℝ)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b

local notation "A₀" => R.block h₀ (R.index h₀ endpt)
local notation "B₀" => R.block h₀ j₀
local notation "turn" => Turns.memory (Full.cap m) j₀
local notation "d₀" => distance P V z m turn sel b
local notation "l₀" => bands P V z m turn sel
local notation "u₀" => Fin.val (endpointCut P z b)

local notation "rawNum" => inputCount m M P V μ hμ weighted R z
local notation "outNum" => outputCount P V μ hμ weighted α R seed z
local notation "label" => bucketAt m M P V μ hμ weighted R z
local notation "rawVal" => rawPayoff P V μ hμ weighted m M R z sel
local notation "proxyVal" => rankValue P V μ hμ weighted α R seed z
local notation "cost" => charge P V μ hμ weighted α R seed z

def evaluate (m : ℕ) (u : Fin (2^Full.cap m)) (s : Bool → Option Bool)
    (t : ℕ) (y : Bool → ℕ) :=
  if hp : s ≠ fun _ => none then
    let l := bands P V z m u s
    let v := fun a => coarse m l (y a) (distance P V z m u s a).val
    Target.payoff P (Scale.levels P V) ⟨s,hp⟩ (2^l) z t (v false) (v true)
  else (P.addr z).score.eval 1 1

theorem raw_evaluate :
    rawVal = evaluate P V z m turn sel label rawNum := by
  unfold rawPayoff evaluate
  split <;> rfl

theorem output_coarse (p : Pattern) (hp : sel = p.val) (hb : p.val b ≠ none) :
    (D₀).canonicalLabel R seed α h₀ j₀ p b ((D₀).T h₀ ((D₀).anchor ((P.addr z).index,b))) =
      coarse m l₀ (outNum b) (d₀).val := by
  have he : (D₀).anchor ((P.addr z).index,b) = u₀ := by cases b <;> rfl

  have hi := selected_source P V μ hμ weighted R z b hp hb
  unfold Heights.canonicalLabel Heights.pairLabel
  rw [he,← hi,Heights.pairVector,point_count _ (Origin.vector_ordered _ _ ()) _ (Cuts.request_upper ..)]
  unfold outputCount
  rw [hp]
  rfl

theorem proxy_evaluate :
    proxyVal = evaluate P V z m turn sel label outNum := by
  unfold rankValue canonicalPayoff evaluate
  split
  · rename_i hp
    let p : Pattern := ⟨sel,hp⟩
    let g (b : Bool) :=
      (D₀).canonicalLabel R seed α h₀ j₀ p b ((D₀).T h₀ ((D₀).anchor ((P.addr z).index,b)))
    let f (b : Bool) := coarse m l₀ (outNum b) (distance P V z m turn sel b).val
    let a (b : Bool) := Target.argument (Scale.levels P V) p (2^l₀) (P.addr z).index b label
    have hg (b : Bool) : a b (g b) = a b (f b) := by
      by_cases h : p.val b = none
      · simp [a,Target.argument,h]
      exact congrArg (a b) (output_coarse P V μ hμ weighted α R seed z b p rfl h)
    exact congrArg₂ (P.addr z).score.eval (hg false) (hg true)
  rfl

theorem diff_le :
    |rawVal - proxyVal| ≤ fee P V R z m / 18 + ∑ b, cost b := by
  have hn := charge_nonneg P V μ hμ weighted α R seed z
  rw [raw_evaluate,proxy_evaluate]
  unfold evaluate
  split
  · rename_i hp
    let a (f : Bool → ℕ) (b : Bool) :=
      coarse m l₀ (f b) (distance P V z m turn sel b).val
    refine le_trans (Target.payoff_charge P (Scale.levels P V) ⟨sel,hp⟩ (2^l₀) z label
      (a rawNum) (a outNum) (2 / (2:ℝ)^l₀) (cost)
      (by positivity) hn ?_) (add_le_add (bands_le_fee P V R z sel) le_rfl)
    intro y hy
    change sel y ≠ none at hy
    rw [charge_eq,countCharge,if_neg hy]
    exact Target.argument_charge _ _ _ _ _ (Cuts.request_upper V.H m h₀ j₀ ⟨sel,hp⟩ y)
      (rawNum y) (outNum y) le_rfl
  rw [sub_self,abs_zero]
  exact add_nonneg (div_nonneg (fee_nonneg _ _ _ _ _) (by norm_num)) (sum_nonneg fun b _ => hn b)

def slack (w : ℝ) :=
  |w| * (fee P V R z m / 18 + ∑ b, cost b) - w * (rawVal - proxyVal)

theorem slack_nonneg (w : ℝ) : 0 ≤ slack P V μ hμ weighted α R seed z w := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (diff_le ..) (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Direct
