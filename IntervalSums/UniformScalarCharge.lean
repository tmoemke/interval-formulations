/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalar
public import IntervalSums.UniformSelectSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar mark charge at a selected source

A raw count and a coded count suffice to recover the entire sum
of mark disagreements. The coded charge uses the true requested
site when it passes the coded test, independently of the choice
made for the other argument.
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

theorem codedCount_candidate {c : Bool} {G : Site n V.H m}
    (hb : pat b = some c) (hg : candidateSite P V R m z b c = some G) :
    let A := G.actual D₀ M (fun _ : Unit => R) () seed
    codedCount P V μ hμ α s R seed z pat b =
      pivotCount (A.vector (G.codedPolicy D₀ α s M) ()) ((D₀).T h₀ (endpt).val) := by
  have he := candidate_spec P V R m z b c hg
  refine codedCount_eq P V μ hμ α s R seed z pat b G he.realized he.height ?_ he.dst ?_ ?_
  · simpa only [requested,hb,Option.some.injEq,candidateIndex] using he.src
  · simpa only [distance,hb,Option.some.injEq] using he.d
  simpa only [route,hb,Option.some.injEq,candidateDir] using he.dir

variable (M) in
def trueAdmitted :=
  Anchor.Certified ((D₀).T (atSite).h.val) ((atSite).codedCells D₀ α s M).1
    ((atSite).codedCells D₀ α s M).2 (endpt).val

theorem coded_count_charge :
    ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed =
      if trueAdmitted M P V μ hμ α s R z b then
        countCharge m (distance P V z m turn sel b) (sel b)
          (rawNum b) (codedCount P V μ hμ α s R seed z sel b) else 0 := by
  by_cases hn : sel b = none
  · rw [coded_charge_empty P V μ hμ α s R seed z b hn,countCharge,if_pos hn,ite_self]
  rw [coded_partition]
  obtain ⟨hg,hs⟩ := selected_serving P V μ hμ false M R z b hn
  by_cases ht : trueAdmitted M P V μ hμ α s R z b
  · rw [if_pos ht,countCharge,if_neg hn,codedChargeAt,if_pos ⟨hg,hs,ht⟩]
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hh := codedCount_candidate P V μ hμ α s R seed z sel b hc
      (selected_candidate P V μ hμ M R z b c hc)
    dsimp only at hh
    rw [hh]
    let G := atSite
    let A := G.actual D₀ M (fun _ : Unit => R) () seed
    let Q := G.codedPolicy D₀ α s M
    have hr : rawNum b = pivotCount (A.W ()).positions ((D₀).T h₀ (endpt).val) := by
      unfold A G Site.actual Site.pair
      dsimp only [PairSample.origin,selectedSite]
      rw [Site.src_between,Site.dst_between]
      rfl
    rw [hr]
    exact congrArg (2 / (2:ℝ)^(m-G.d.val/2) * ·)
      (prefix_exact (A.W ()).positions (A.vector Q ()) (A.positions_ordered ())
        (A.vector_ordered Q ()) ((D₀).T h₀ (endpt).val)).symm
  rw [if_neg ht,codedChargeAt,if_neg (fun h => ht h.2.2)]

theorem coded_count_charge_agree (he : sel = picked) :
    ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed =
      countCharge m (distance P V z m turn sel b) (sel b)
        (rawNum b) (codedCount P V μ hμ α s R seed z sel b) := by
  rw [coded_count_charge]
  by_cases hn : sel b = none
  · rw [countCharge,if_pos hn,ite_self]
  exact if_pos (selected_admitted P V μ hμ α s M R z b he hn)

end
end IntervalSums.TurnRead.Physical.Direct

