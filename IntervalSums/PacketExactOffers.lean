/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactArms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a realized candidate grid to the receiving path

The first grid in each direction uses the physical cells of the
singleton. A nonzero neighbor lookup uses the same cells as the
receiving arm whenever this arm is present.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u M : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m M (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose M ω)
    (k : Distance m)

include hr hw

theorem own_offer (b : Bool) :
    offers (placement node d hn) w u k 0 b false =
      some (mappedCells d.weighted r.X u r.x r.x (d.T u) (PatternRoles.singleton m) M) := by
  rw [offers,cells_eq node d hn r hr w hw]
  simp only [candidate,indicates,Fin.val_zero,Nat.add_zero,pow_zero,Nat.div_one,
    Option.some.injEq,Bool.false_eq_true,if_false]
  split
  · rename_i h
    rw [h.choose_spec.2]
  · rename_i h
    exact (h ⟨r.x,r.occ,rfl⟩).elim

theorem near_offer (b : Bool) (hc : Placement.enabled w.1 (receiving (k u b) b)) :
    offers (placement node d hn) w u k 0 b true =
      pathCells (placement node d hn) w (receiving (k u b) b) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ hc
  cases z with
  | inr v =>
    have he : some v.level = none := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inl a =>
    have hrb : (a.right,a.sourceRight) = (!b,b) :=
      Arm.colors.injective (colors.injective (congrArg Prod.fst hz))
    have ht : a.t = 0 := congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have hk : a.k = k u b := congrArg (fun s : Fin 16 × Route m => s.2.1) hz
    have hu : a.h = u := by simpa [ht] using a.height
    have hj : (if a.sourceRight then a.i else a.i+1) = r.x := by
      have h := a.node
      rw [ht,(Prod.mk.inj hrb).1] at h
      rw [(Prod.mk.inj hrb).2]
      cases b <;> simpa using h
    have hi : a.blockIndex ∈ r.X.occupied u := by simpa only [hu] using a.block_mem
    have he : if b then r.x + 1 = a.blockIndex else a.blockIndex + 1 = r.x := by
      unfold Arm.blockIndex
      rw [(Prod.mk.inj hrb).2] at hj ⊢
      cases b <;> simp at hj ⊢ <;> omega
    rw [← hz,pathCells_arm node d hn r hr w hw a,hu,hk,hj,offers,cells_eq node d hn r hr w hw]
    simp only [candidate,indicates,Fin.val_zero,Nat.add_zero,pow_zero,Nat.div_one,if_true]
    have h : ∃ i, i ∈ r.X.occupied u ∧ if b then r.x + 1 = i else i + 1 = r.x :=
      ⟨a.blockIndex,hi,he⟩
    rw [dif_pos h]
    have hx := h.choose_spec.2
    have heq : h.choose = a.blockIndex := by
      generalize h.choose = i at hx ⊢
      split_ifs at he hx <;> omega
    rw [heq]

end
end IntervalSums.RankData.Cuts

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

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted
local notation "tab" => table P V hε hε' μ hμ weighted hn (Packet.tuple (pkg)) (Packet.context (pkg))
local notation "dist" => distances P V m (Packet.tuple (pkg))

include H

theorem own_offer (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none) (b : Bool) :
    (tab) 0 b false = some (Cuts.mappedCells weighted H.ranks (pkg).height (H.blockIndex t) (H.blockIndex t)
      ((coords).T (pkg).height) (PatternRoles.singleton m) M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m ⟨hw.occurs,hl⟩
  refine (Cuts.own_offer (fun y => node P V hε hε' (pkg).tuple y m) coords hn r hr
    (pkg).context hw.actual_monitor.1 dist b).trans ?_
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have he : (H.ranks.block (pkg).height (H.blockIndex t)).lo =
      (r.X.block (pkg).height r.x).lo := ha.trans r.cuts.left
  have hf : (H.ranks.block (pkg).height (H.blockIndex t)).hi =
      (r.X.block (pkg).height r.x).hi := Nat.succ.inj (hb.trans r.cuts.right)
  change some (Cuts.mappedCells weighted r.X (pkg).height _ _ _ _ _) = _
  dsimp only [Cuts.mappedCells]
  rw [he,hf]
  rfl

theorem near_offer (ht : 0 < T.count t) (b : Bool)
    (hen : Placement.enabled (pkg).context.1 (Cuts.receiving ((dist) (pkg).height b) b)) :
    (tab) 0 b true =
      some (Cuts.mappedCells weighted H.ranks (pkg).height
        (if b then H.blockIndex t + 1 else H.blockIndex t - 1) (H.blockIndex t)
        ((coords).T (pkg).height) ((dist) (pkg).height b) M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m ⟨hw.occurs,hw.arm_label hen⟩
  exact (Cuts.near_offer (fun y => node P V hε hε' (pkg).tuple y m) coords hn r hr
    (pkg).context hw.actual_monitor.1 dist b hen).trans (H.receiving_cells t ht _ b hen)

end VerifierTree

end
end IntervalSums.TurnRead.Physical
