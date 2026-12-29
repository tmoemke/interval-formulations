/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar displacement using only the Lipschitz estimate

Every evaluation is the original score on two points of the unit
square. A constant offset of the score cancels, including with a
completely inactive pattern. For one common pattern the error is the
shared coarsening charge and the two changes in pivot counts.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)
    (pat : Bool → Option Bool) (b : Bool)

local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "turn" => Turns.memory (Full.cap m) j₀
local notation "sel" => rankSelection P V μ hμ false m M R z
local notation "picked" => codedSelection P V μ hμ α s M R z
local notation "endpt" => endpointCut P z b
local notation "d₀" => distance P V z m turn pat b
local notation "rawNum" => inputCount m M P V μ hμ false R z
local notation "rawVal" => rawPayoff P V μ hμ false m M R z sel
local notation "atSite" => selectedSite P V μ hμ false M R z b (m := m)

private theorem eval_witness (u : Fin (2^Full.cap m)) (t : ℕ) (x : Bool → ℕ) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, ∃ b ∈ Set.Icc (0:ℝ) 1,
      evaluate P V z m u pat t x = (P.addr z).score.eval a b := by
  unfold evaluate
  split
  · exact ⟨_,Target.argument_mem _ _ _ _ _ _ _,_,Target.argument_mem _ _ _ _ _ _ _,rfl⟩
  exact ⟨1,⟨zero_le_one,le_rfl⟩,1,⟨zero_le_one,le_rfl⟩,rfl⟩

theorem evaluate_diameter (u : Fin (2^Full.cap m)) (pat' : Bool → Option Bool)
    (t t' : ℕ) (x y : Bool → ℕ) :
    |evaluate P V z m u pat t x - evaluate P V z m u pat' t' y| ≤ 1 := by
  obtain ⟨a,ha,b,hb,hx⟩ := eval_witness P V z pat u t x
  obtain ⟨c,hc,d,hd,hy⟩ := eval_witness P V z pat' u t' y
  rw [hx,hy]
  have hi {p q : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (k : q ∈ Set.Icc (0:ℝ) 1) :
      |p-q| ≤ 1 := by
    obtain ⟨hl,hu⟩ := h
    obtain ⟨kl,ku⟩ := k
    rw [abs_le]
    constructor <;> linarith
  exact ((P.addr z).score.lip ha hb hc hd).trans (max_le (hi ha hc) (hi hb hd))

theorem evaluate_change (t : ℕ) (x y : Bool → ℕ) :
    |evaluate P V z m turn pat t x - evaluate P V z m turn pat t y| ≤
      fee P V R z m / 18 + ∑ b, countCharge m (distance P V z m turn pat b)
        (pat b) (x b) (y b) := by
  let c (a : Bool) := countCharge m (distance P V z m turn pat a) (pat a) (x a) (y a)
  have hc (a : Bool) : 0 ≤ c a := ite_nonneg le_rfl (mul_nonneg (by positivity) (abs_nonneg _))
  unfold evaluate
  split
  · rename_i hp
    let l := bands P V z m turn pat
    let g (f : Bool → ℕ) (a : Bool) := coarse m l (f a) (distance P V z m turn pat a).val
    refine le_trans (Target.payoff_charge P (Scale.levels P V) ⟨pat,hp⟩ (2^l) z t
      (g x) (g y) (2 / (2:ℝ)^l) c (by positivity) hc ?_)
      (add_le_add (bands_le_fee P V R z pat) le_rfl)
    intro a ha
    change pat a ≠ none at ha
    unfold c countCharge
    rw [if_neg ha]
    exact Target.argument_charge _ _ _ _ _ (Cuts.request_upper V.H m h₀ j₀ ⟨pat,hp⟩ a)
      (x a) (y a) le_rfl
  rw [sub_self,abs_zero]
  exact add_nonneg (div_nonneg (fee_nonneg _ _ _ _ _) (by norm_num)) (sum_nonneg fun a _ => hc a)

theorem coded_diameter :
    |rawVal - codedPayoff P V μ hμ α s R seed z pat| ≤ 1 := by
  rw [raw_evaluate,codedPayoff]
  exact evaluate_diameter P V z sel turn pat _ _ _ _

theorem coded_compare :
    |rawVal - codedPayoff P V μ hμ α s R seed z sel| ≤
      fee P V R z m / 18 + ∑ b, countCharge m (distance P V z m turn sel b)
        (sel b) (rawNum b) (codedCount P V μ hμ α s R seed z sel b) := by
  rw [raw_evaluate,codedPayoff]
  exact evaluate_change P V R z sel _ _ _

end
end IntervalSums.TurnRead.Physical.Direct

