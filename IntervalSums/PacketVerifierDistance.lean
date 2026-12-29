/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierReceive
public import IntervalSums.PacketArmRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical addresses and distances for a predicted argument

All starting roles use the absolute index at the target. Recover its
directional lookup in the sampled rank vector from the tuple's stored
turns, independently of its local witness.
-/
namespace IntervalSums.RankData.Cuts
open Upper Upper.NamedKey Upper.NamedKey.PatternRoles
noncomputable section

def requestIndex (i : ℕ) (p : Pattern) (a : Bool) :=
  if p.val a = some true then (if a then i+1 else i-1) else i

def requestDistance (H m h i : ℕ) (p : Pattern) (a : Bool) :=
  if p.val a = some true then lookup H m h (Turns.memory _ i) a else singleton m

def requestBands (H m h i : ℕ) (p : Pattern) :=
  min (m - (requestDistance H m h i p false).val/2)
      (m - (requestDistance H m h i p true).val/2)

theorem requested {i j : ℕ} {p : Pattern} {a : Bool}
    (hi : indicates p a i j) : requestIndex j p a = i := by
  unfold requestIndex
  unfold indicates at hi
  split_ifs at * <;> omega

end
end IntervalSums.RankData.Cuts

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

theorem forecast_lookup (hl : (owner).2 ≠ none) (a : Bool) :
    distances P V m (topP).tuple levelAt a =
      PatternRoles.lookup V.H m levelAt (Turns.memory _ (H.blockIndex t)) a := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hl
  have he := occupied_memory H.projected (H.occupied t ht) hc
  rw [← H.ranks_eq] at he
  have hb : (owner).2 = some (Turns.memory k (H.blockIndex t)) := hc.trans (congrArg some he)
  have h₀ : 0 + Full.cap m ≤ k := by omega
  change distancesAt m id (owner) (owner).1.level.val a = _
  rw [distancesAt,hb,Option.map_some,Option.getD_some,Nat.sub_self,id_eq,
    ancestor_memory h₀,pow_zero,Nat.div_one]
  rfl

theorem forecast_distance (hl : (owner).2 ≠ none) (p : Pattern) (a : Bool) :
    (topP).forecastDistance p a = Cuts.requestDistance V.H m levelAt (H.blockIndex t) p a := by
  unfold Packet.forecastDistance distance Cuts.requestDistance
  change (if p.val a = some true then distances P V m (topP).tuple levelAt a else _) = _
  rw [H.forecast_lookup t ht hl]

theorem forecast_bands (hl : (owner).2 ≠ none) (p : Pattern) :
    (topP).bandCount p = Cuts.requestBands V.H m levelAt (H.blockIndex t) p := by
  change min (m - ((topP).forecastDistance p false).val/2)
      (m - ((topP).forecastDistance p true).val/2) = _
  rw [H.forecast_distance t ht hl,H.forecast_distance t ht hl]
  rfl

theorem target_index {p : Pattern} {z : Z} (hz : (topP).startsAt weight p z) :
    H.ranks.index levelAt (P.addr z).cut = H.blockIndex t := by
  obtain ⟨hl,_,_,_,ha,hb⟩ := hz
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hl
  exact (H.ranks.mem_block (H.ranks.index_mem _ _) _).mp
    ⟨h₁.le.trans ha,hb.trans (Nat.succ.inj h₂).ge⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
