/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPairPick
public import IntervalSums.PacketMarkOriginStart
public import IntervalSums.PacketPolicyBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The selected occurrence carries the actual sampled mark -/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)



variable (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))

local notation "coords" => heights P V μ hμ weighted
local notation "loc" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "enabledAt" => keptDistance P V h dir d
local notation "colorAt" => Cuts.sourceColor dir

namespace VerifierTree

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    (i : Fin (perfect (m-d.val/2)).size)
    (F : MarkData M d → PhysicalSeeds m M → ℝ)

theorem select_pair_mark (t : fullTuple) (ht : 0 < T.count t) :
    (selectPair h dir d H.ranks t.2.2.2.2).elim 0 (fun x => F (x.mark coords h d i) x.seed) =
    (enabledAt t.2.2.2.2.tuple) * (markStart h colorAt d i H.ranks t.2.2.2.2.location).elim 0
      (fun z => F z t.2.2.2.2.seed) := by
  let p := t.2.2.2.2
  let x := H.ranks.index h (src p.tuple).1.lo
  by_cases hs : source h (src p.tuple)
  · by_cases hd : sourceDistance P V m p.tuple h dir = d ∧ (dir = none ∨ 0 < d.val)
    · have he := (H.mark_start t ht h dir d hs hd).2.2 i
      rw [he,keptDistance,if_pos hd,one_mul]
      unfold selectPair
      dsimp only
      by_cases hg : Cuts.present H.ranks h x dir
      · rw [if_pos ⟨hs,hd.1,hd.2,hg⟩,if_pos hg]
        rfl
      rw [if_neg (fun u => hg u.2.2.2),if_neg hg]
      rfl
    unfold selectPair
    dsimp only
    rw [if_neg (fun u => hd ⟨u.2.1,u.2.2.1⟩),keptDistance,if_neg hd,zero_mul]
    rfl
  unfold selectPair markStart
  dsimp only
  rw [if_neg (fun u => hs u.1),if_neg (show ¬ source h (src t.2.2.2.2.location.1) from hs)]
  exact (mul_zero _).symm

include H in
theorem sampled_pair_mark :
    T.total (fun t => (sampledPair h dir d T t).elim 0
      (fun x => F (x.mark coords h d i) x.seed)) =
    sampledMark P V hε hε' μ hμ weighted hn α raw h colorAt d i enabledAt F T := by
  rw [sampledMark,dif_pos H.projected,← Tree.accumulate_top]
  refine Tree.accumulate_eq_total _ _ _ fun x hx => ?_
  rw [sampledPair,dif_pos H.projected]
  exact H.select_pair_mark h dir d i F x.top (Tree.count_top_of_mem_subtrees hx)


theorem pair_policy_bound (t : fullTuple) (ht : 0 < T.count t) :
    (selectPair h dir d H.ranks t.2.2.2.2).elim 0
      (fun x => (2:ℝ)⁻¹ ^ (m-d.val/2) * x.budget coords h d dir α) ≤
      t.2.2.2.2.policyCost h dir d := by
  unfold selectPair
  dsimp only
  split
  · rename_i hyes
    obtain ⟨hs,hd,hpos,hpair⟩ := hyes
    obtain ⟨he,hc,_⟩ := H.mark_start t ht h dir d hs ⟨hd,hpos⟩
    have hu := he.mpr hpair
    rw [Packet.policyCost,if_pos ⟨hs,hd,hu⟩,hc hu]
    dsimp only [Option.elim,PairSample.budget,PairSample.search,Heights.pairPolicy]
    rw [inv_pow,mul_comm,← div_eq_mul_inv]
    exact le_rfl
  exact Packet.policyCost_nonneg _ _ _ _

include H in
theorem pair_policy_total :
    T.total (fun t => (sampledPair h dir d T t).elim 0
      (fun x => (2:ℝ)⁻¹ ^ (m-d.val/2) * x.budget coords h d dir α)) ≤
      T.total (fun t => t.2.2.2.2.policyCost h dir d) := by
  refine T.total_le_occurs _ _ fun t ht => ?_
  rw [sampledPair,dif_pos H.projected]
  exact H.pair_policy_bound h dir d t ht

end VerifierTree
end
end IntervalSums.TurnRead.Physical
