/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing one address via its two integer counts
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

variable (m M) in
def inputCount :=
  (D₀).rawCount h₀ A₀ B₀ d₀ M u₀

def outputCount :=
  pivotCount ((D₀).pairVector h₀ A₀ B₀ d₀ seed α (route sel b)) ((D₀).T h₀ u₀)

theorem inputCount_lt : inputCount m M P V μ hμ weighted R z b < 2^m := by
  let v := ((D₀).rawWitness h₀ A₀ B₀ d₀ M).positions
  apply lt_of_le_of_lt (b := (Comparison.Pivot.Band.perfect (m-(d₀).val/2)).size) _ (tree_bound ..)
  change pivotCount v _ ≤ _
  refine (sum_le_sum (g := fun _ => 1) (fun _ _ => ?_)).trans ?_
  · split <;> simp
  simp

def countCharge (m : ℕ) (d : Fin (Full.cap m)) (s : Option Bool) (x y : ℕ) : ℝ :=
  if s = none then 0 else 2 / (2:ℝ)^(m-d.val/2) * |(x:ℝ) - y|

theorem charge_eq :
    charge P V μ hμ weighted α R seed z b =
      countCharge m d₀ (sel b) (inputCount m M P V μ hμ weighted R z b)
        (outputCount P V μ hμ weighted α R seed z b) := by
  unfold countCharge
  by_cases hs : sel b = none
  · rw [if_pos hs,charge,hs]
  rw [if_neg hs]
  let d := d₀
  let F : PairSample m M := ⟨A₀,B₀,seed⟩

  let A := F.origin D₀ h₀ d
  let p := F.search D₀ h₀ d (route sel b) α
  have he : |(inputCount m M P V μ hμ weighted R z b : ℝ) -
      outputCount P V μ hμ weighted α R seed z b| =
      F.disagreements D₀ h₀ d (route sel b) α u₀ :=
    prefix_exact (A.W ()).positions (A.vector p ()) (A.positions_ordered ())
      (A.vector_ordered p ()) ((D₀).T h₀ u₀)
  rw [he]
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hs
  unfold d
  rw [charge]
  unfold distance route
  rw [hc]
  cases c <;> rfl

theorem selected_source {p : Pattern} (hp : sel = p.val) (hb : p.val b ≠ none) :
    R.index h₀ endpt = Cuts.requestIndex j₀ p b := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hb
  have he : sel b = some c := by rw [hp,hc]
  rw [Cuts.requestIndex,hc]
  unfold rankSelection at he
  dsimp only at he
  split at he
  · rename_i h
    cases he
    exact h.2.1
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false] at he ⊢ <;>
    split at he <;> first | contradiction | skip
  all_goals
    rename_i h
    cases he
    have := h.2.2.1
    simp only [if_true]
    omega

def coarse (m l y d : ℕ) := y / (2^(m-d/2) / 2^l)

variable (m M) in
def bucketAt := Target.bucket (2^l₀) h₀ (R.r (P.addr z).cut)

theorem bucketAt_lt : bucketAt m M P V μ hμ weighted R z < 2^m :=
  (Target.bucket_lt (Nat.two_pow_pos _) _ _).trans_le
    (Nat.pow_le_pow_right (by decide) ((min_le_left _ _).trans (Nat.sub_le _ _)))
end
end IntervalSums.TurnRead.Physical.Direct
