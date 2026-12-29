/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSite
public import IntervalSums.PacketExactTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Each realized site is charged exactly once by the sampled tree

A contribution reads only the source packet. Projection certifies
the source interval and the raw visibility of the opposite block.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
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

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}


open RankData Direct
local notation "coords" => heights P V μ hμ weighted

variable (F : Fee n m)

namespace Packet

def covers (p : saved) (h : Fin (V.H+1)) (c : Fin (n+1)) :=
  (src p.tuple).2 ≠ none ∧ h.val = p.height ∧
  (src p.tuple).1.lo.val ≤ c.val ∧ c.val ≤ (src p.tuple).1.hi.val

def siteFee (p : saved) (dir : Option Bool) : ℝ :=
  let d := sourceDistance P V m p.tuple p.height dir
  if (src p.tuple).2 ≠ none ∧ p.height ≤ V.H ∧ Site.retained dir d ∧
      p.descent p.height (Cuts.sourceColor dir) d then
    (p.endpoints p.height (Cuts.sourceColor dir) d).elim 0
      (F p.height dir d (src p.tuple).1.lo (src p.tuple).1.hi)
  else 0

def siteFees (t : fullTuple) : ℝ := ∑ dir, t.2.2.2.2.siteFee F dir

end Packet

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H
theorem covers_count (h : Fin (V.H+1)) (c : Fin (n+1)) :
    (∑ j : T.Node, if (T.tupleAt j).2.2.2.2.covers h c then (1:ℝ) else 0) = 1 := by
  let g : Fin (2^k) → ℝ := fun _ => 1
  have he := read id c g (carries k) le_rfl h.isLt.le H.projected
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨_,hw⟩ := H.witness (T.tupleAt j) (node_count (T := T) j)
  rw [hw.tuple]
  unfold Packet.covers observe localRead
  cases (src (T.tupleAt j).2.2.2.2.tuple).2 <;>
    simp [g,Packet.height,level,eq_comm]

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) (dir : Option Bool)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "owner" => src (Packet.tuple (pkg))

include ht
private theorem siteFee_marked (hl : (owner).2 ≠ none) :
    (pkg).siteFee F dir =
      ∑ G : Site n V.H m, if G.atBlock H.ranks (pkg).height (H.blockIndex t) dir then
        G.fee coords M F else 0 := by
  let d := sourceDistance P V m (pkg).tuple (pkg).height dir
  have hd : d = Site.range V.H m (pkg).height (H.blockIndex t) dir := by
    cases dir
    · rfl
    · exact H.forecast_lookup t ht hl _
  have hx : H.blockIndex t ∈ H.ranks.occupied (pkg).height := H.ranks.index_mem _ _
  rw [Site.fee_sum H.ranks coords M F _ _ dir d hx hd,Packet.siteFee]
  dsimp only
  by_cases hr : Site.retained dir d
  · have hp : dir = none ∨ 0 < d.val := hr.imp_right And.left
    obtain ⟨he,hc,_⟩ := H.mark_start t ht (pkg).height dir d
      ⟨rfl,Option.isSome_iff_ne_none.mpr hl⟩ ⟨rfl,hp⟩
    by_cases hv : (pkg).height ≤ V.H ∧
        (pkg).descent (pkg).height (Cuts.sourceColor dir) d

    · rw [if_pos ⟨hl,hv.1,hr,hv.2⟩,if_pos ⟨hv.1,hr,he.mp hv.2⟩,hc hv.2,Option.elim_some]
      obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hl
      have h₃ : (ends H.ranks (pkg).height (H.blockIndex t)).1 = (owner).1.lo := Fin.ext h₁
      have h₄ : (ends H.ranks (pkg).height (H.blockIndex t)).2 = (owner).1.hi :=
        Fin.ext (Nat.succ.inj h₂)
      rw [h₃,h₄]
      rfl
    exact (if_neg (fun h => hv ⟨h.2.1,h.2.2.2⟩)).trans
      (if_neg (fun h => hv ⟨h.1,he.mpr h.2.2⟩)).symm
  exact (if_neg (fun h => hr h.2.2.1)).trans (if_neg (fun h => hr h.2.1)).symm

theorem atBlock_iff (hl : (owner).2 ≠ none) (G : Site n V.H m) :
    G.atBlock H.ranks (pkg).height (H.blockIndex t) dir ↔
      G.Realized H.ranks ∧ G.dir = dir ∧ (pkg).covers G.h G.lo := by
  unfold Site.atBlock Packet.covers
  rw [and_iff_right hl]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hh
  obtain ⟨hl,hu⟩ := H.block_bounds t ht hl
  unfold Site.src
  rw [hh,← hl,← Nat.succ.inj hu]
  exact (H.ranks.mem_block (H.ranks.index_mem (pkg).height (owner).1.lo) G.lo).symm

theorem siteFee_node :
    (pkg).siteFee F dir =
      ∑ G : Site n V.H m, if G.Realized H.ranks ∧ G.dir = dir ∧
        (pkg).covers G.h G.lo then G.fee coords M F else 0 := by
  by_cases hl : (owner).2 ≠ none
  · rw [H.siteFee_marked F t ht dir hl]
    exact sum_congr rfl fun G _ => if_congr (H.atBlock_iff t ht dir hl G) rfl rfl
  simp [Packet.siteFee,Packet.covers,hl]

omit ht in
theorem siteFees_node : ∀ t : fullTuple, 0 < T.count t →
    Packet.siteFees F t =
      ∑ G : Site n V.H m, if G.Realized H.ranks ∧ t.2.2.2.2.covers G.h G.lo then
        G.fee coords M F else 0 := by
  intro t ht
  simp only [Packet.siteFees,H.siteFee_node F t ht]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_eq_single_of_mem G.dir (mem_univ _)]
  · simp
  intro dir _ hne
  exact if_neg fun h => hne h.2.1.symm

omit ht in
theorem siteFees_total : T.total (Packet.siteFees F) = Site.tally H.ranks coords M F := by
  rw [← T.sum_nodes]
  simp_rw [fun j => H.siteFees_node F (T.tupleAt j) (node_count (T := T) j)]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : G.Realized H.ranks
  · have hh := congrArg (· * G.fee coords M F) (H.covers_count G.h G.lo)
    simpa only [hg,true_and,if_true,sum_mul,ite_mul,one_mul,zero_mul] using hh
  simp [hg]

end VerifierTree
end
end IntervalSums.TurnRead.Physical
