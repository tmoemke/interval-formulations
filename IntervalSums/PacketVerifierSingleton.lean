/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierPair
public import IntervalSums.PacketPopulationProxy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical predictions on a singleton target

For every labelled occurrence the singleton prediction, including
a padded argument of a one-sided pattern, is computed on the true
rank block in the sampled derivation. No assumption on the number of
active bands is required.
-/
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
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

namespace Packet
variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)
    (b : Fin 16) (d : Fin (Full.cap m)) (he : p.descent p.height b d)


theorem source_slot (dir : Option Bool) :
    p.downSlot p.height (Cuts.sourceColor dir) d = Cuts.sourceSlot d dir := by
  simp [downSlot,Cuts.sourceSlot]

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2



local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include ht

theorem block_bounds (hl : (owner).2 ≠ none) :
    (H.block t).lo = (owner).1.lo.val ∧ (H.block t).hi + 1 = (owner).1.hi.val + 1 := by
  obtain ⟨_,_,_,hc⟩ := canonical_subtree H.projected H.ranks_eq (H.occupied t ht) hl
  exact hc.endpoints (H.ranks.index_mem _ _)

set_option maxHeartbeats 600000 in
theorem source_pair {x : Samples P V}
    (hw : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (r : Node P V (topP).tuple m) (hr : node P V hε hε' (topP).tuple x m = some r)
    (y : ℕ) (hy : y ∈ r.X.occupied levelAt)
    (hne : y = r.x ∨ y+1 = r.x ∨ r.x+1 = y)
    (B : Marks.Block) (hl : B.lo = (r.X.block levelAt y).lo) (hh : B.hi = (r.X.block levelAt y).hi)
    (d : Fin (Full.cap m)) :
    let dir := Cuts.direction r.x y
    (topP).descent levelAt (Cuts.sourceColor dir) d ∧
    (topP).sourceForecast (Cuts.sourceColor dir) d =
      (coords).pairVector levelAt (H.block t) B d (topP).seed α dir := by
  intro dir
  have lab : (owner).2 ≠ none := by
    by_contra hn
    rw [absent P V hε hε' (topP).tuple x m (fun h => h.2 hn)] at hr
    contradiction
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht lab
  have h := Cuts.pair_at (fun z => node P V hε hε' (topP).tuple z m) coords hn r hr
    (topP).context hw.actual_monitor.1 α d y hy hne (H.block t) B h₁ h₂ hl hh
  dsimp only at h
  rw [← (topP).source_slot] at h
  obtain ⟨he,hH,hp⟩ := h
  refine ⟨he,?_⟩
  let A₀ := (topP).sourceData (Cuts.sourceColor dir) d he
  let B₀ := (coords).pairOrigin levelAt (H.block t) B d (topP).seed
  let q := (coords).pairPolicy levelAt (H.block t) B d M α dir
  refine Origin.from_header A₀ B₀ q (H.coords_mono t d) _ hH rfl ?_
  have hq : (topP).sourcePolicy (Cuts.sourceColor dir) d he = q := hp
  rw [← hq]
  exact H.source_forecast_eq t ht he

theorem singleton_forecast (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) :
    (topP).sourceForecast (Cuts.sourceColor none) d =
      (coords).pairVector levelAt (H.block t) (H.block t) d (topP).seed α none := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m ⟨hw.occurs,hl⟩
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have h := H.source_pair t ht hw r hr r.x r.occ (Or.inl rfl) (H.block t)
    (ha.trans r.cuts.left) (Nat.succ.inj (hb.trans r.cuts.right)) d
  rw [Cuts.direction,if_pos rfl] at h
  exact h.2

theorem singleton_predicted (hl : (owner).2 ≠ none) (p : Pattern) (a : Bool)
    (ha : p.val a ≠ some true) :
    let d := distance (distances P V m (topP).tuple) levelAt (0,p,0) a
    (topP).predicted p a =
      (coords).pairVector levelAt (H.block t) (H.block t) d (topP).seed α none := by
  intro d
  refine Eq.trans ?_ (H.singleton_forecast t ht hl d)
  rw [Packet.sourceForecast,(topP).source_slot,Packet.predicted,forecast]
  dsimp only
  rw [Cuts.startSlot,if_neg ha]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
