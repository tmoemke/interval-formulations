/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkNameFixed
public import IntervalSums.PacketMarkData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Changing the comparison seed at the verifier
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison.Pivot.Band.MarkRoute Comparison.Pivot.Band Anchor.Subdivision.Witness
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw

variable (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)

set_option maxHeartbeats 650000 in
omit [Fintype Z] in
theorem markEnd_fixed (ω : Samples P V) (v : Choice P V k) (σ τ : PhysicalSeeds m M) :
    markEnd h b d i (⟨v,σ,(cat).pick ω v σ⟩ : location) =
      markEnd h b d i (⟨v,τ,(cat).pick ω v τ⟩ : location) := by
  let p := placement P V hε hε' v μ hμ weighted hn m
  let s := markSlot h b d v
  let w := p.choose M ω
  let D := fun seed => watch P V hε hε' μ hμ weighted hn α v (w,seed)
  unfold markEnd
  dsimp only
  split
  · unfold markRead
    dsimp only
    by_cases he : Placement.enabled w s
    · let j : {u // Placement.enabled w u} := ⟨s,he⟩
      have ho := ((Placement.enabled_iff w p ω rfl s).mp he).2
      have heq := Placement.data_name p ω s.1 (PatternRoles.Route.source s.2)
        σ τ ho ((D σ).policy j) ((D τ).policy j) ((D σ).scope j) i
      rw [dif_pos (show Placement.enabled ((cat).pick ω v σ).1 (markSlot h b d v) from he),
        dif_pos (show Placement.enabled ((cat).pick ω v τ).1 (markSlot h b d v) from he)]
      exact congrArg (fun l => some (Cuts.pathCells p (w,σ) s,l,
        cut id h (rankTest (m-d.val/2) h i) v)) heq
    rw [dif_neg (show ¬ Placement.enabled ((cat).pick ω v σ).1 (markSlot h b d v) from he),
        dif_neg (show ¬ Placement.enabled ((cat).pick ω v τ).1 (markSlot h b d v) from he)]
  · rfl

end
end IntervalSums.TurnRead.Physical
