/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPayment
public import IntervalSums.UniformSelect
public import IntervalSums.PacketSignedSlack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar scores at a specified source pattern

The coded calculation uses the source requested by the pattern.
An endpoint may be tested in a block distinct from its actual block.
Only the true pattern is used for the raw benchmark.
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

def requested (j : ℕ) (pat : Bool → Option Bool) (b : Bool) :=
  if pat b = some true then (if b then j+1 else j-1) else j

def codedCount :=
  let B := R.block h₀ (requested j₀ pat b)
  let C := R.block h₀ j₀
  let A := (D₀).pairOrigin h₀ B C d₀ seed
  let v := (D₀).rawView h₀ B C d₀ M
  let r := EndpointMode.coded (Site.rule D₀ α s)
  let Q := (D₀).policy h₀ α (route pat b) (some (r.bounds M h₀ v))
  pivotCount (A.vector Q ()) ((D₀).T h₀ (endpt).val)

def codedPayoff :=
  let t := Target.bucket (2^bands P V z m turn pat) h₀ (R.r (P.addr z).cut)
  evaluate P V z m turn pat t (codedCount P V μ hμ α s R seed z pat)

def codedValue := codedPayoff P V μ hμ α s R seed z picked

theorem codedCount_eq (G : Site n V.H m)
    (hr : G.Realized R) (hh : G.h.val = h₀) (hi : G.src R = requested j₀ pat b)
    (hj : G.dst R = j₀) (hd : G.d = d₀) (ho : G.dir = route pat b) :
    let A := G.actual D₀ M (fun _ : Unit => R) () seed
    codedCount P V μ hμ α s R seed z pat b =
      pivotCount (A.vector (G.codedPolicy D₀ α s M) ()) ((D₀).T h₀ (endpt).val) := by
  dsimp only [Site.actual,Site.pair,PairSample.origin,Site.codedPolicy,Site.codedCells]
  rw [G.view_eq R D₀ M hr,hh,hi,hj,hd,ho]
  rfl

theorem codedChargeAt_nonneg (G : Site n V.H m) :
    0 ≤ codedChargeAt P V μ hμ M G R z b α s seed := by
  unfold codedChargeAt
  split
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one)
  exact le_rfl

theorem coded_partition :
    ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed =
      codedChargeAt P V μ hμ M atSite R z b α s seed := by
  refine sum_eq_single_of_mem _ (mem_univ _) fun G _ hG => if_neg fun h => ?_
  exact hG (serving_selected P V μ hμ false M G R z b h.1 h.2.1).2

theorem coded_charge_empty (hn : sel b = none) :
    ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed = 0 := by
  refine sum_eq_zero fun G _ => if_neg fun h => ?_
  exact (serving_selected P V μ hμ false M G R z b h.1 h.2.1).1 hn

theorem requested_selected (hb : sel b ≠ none) :
    R.index h₀ endpt = requested j₀ sel b := by
  have hn : sel ≠ fun _ => none := fun h => hb (congrFun h b)
  exact selected_source P V μ hμ false R z b (p := ⟨sel,hn⟩) rfl hb

end
end IntervalSums.TurnRead.Physical.Direct

