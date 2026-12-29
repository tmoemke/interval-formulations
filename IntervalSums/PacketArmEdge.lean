/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketArmRoute
public import IntervalSums.PacketVerifierScaleEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The data carried by an occupied arm

Both endpoints of a matched edge recover the same forecast, endpoint
cells and two scale exponents. The same holds at the meeting and at
the source, where the descending verification starts.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace RankData.Cuts

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw

theorem meeting_cells (s : Fin 16 × Route m) (hs : atMeeting s)
    (he : Placement.enabled w.1 s) :
    pathCells (placement node d hn) w s = pathCells (placement node d hn) w (otherSlot s) := by
  obtain ⟨z,rfl⟩ := enabled_path node d hn r hr w hw s he
  cases z with
  | inr _ => exact False.elim hs
  | inl a =>
    rw [arm_other_slot a hs]
    exact arm_cells node node d hn r r hr hr w w hw hw (a.same_other hs)

theorem switch_cells (k : Fin (Full.cap m)) (side : Bool)
    (he : Placement.enabled w.1 (switchUpSlot k side)) :
    pathCells (placement node d hn) w (switchUpSlot k side) =
      pathCells (placement node d hn) w (switchDownSlot k side) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ he
  cases z with
  | inr v =>
    have he : some v.level = none := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inl a =>
    have hk : a.k = k := congrArg (fun s => s.2.1) hz
    have hrb : (a.right,a.sourceRight) = (side,side) :=
      Arm.colors.injective (colors.injective (congrArg Prod.fst hz))
    have ht : a.t = 0 := congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have hb : a.sourceRight = side := congrArg Prod.snd hrb
    have hs : a.right = a.sourceRight := (congrArg Prod.fst hrb).trans hb.symm
    subst k side
    obtain ⟨hl,hh⟩ := switch_blocks a ht hs r.cuts
    have hu : a.h = u := by simpa [ht] using a.height
    rw [← switchUpSlot_eq a ht hs,← switchDownSlot_eq a ht hs,
      pathCells_eq node d hn r hr w hw (.inl a),
      pathCells_eq node d hn r hr w hw (.inr (switchDown a ht hs)),hl,hh]
    have h₀ : levelAt u (Route.source (Paths.slot colors (.inl a)).2) = u :=
      (arm_level a).trans hu
    rw [h₀]
    rfl

end RankData.Cuts
end
end IntervalSums

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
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

open Comparison.Pivot.Band

namespace Packet

variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)

def armReport (d : Fin (Full.cap m)) (s : Fin 16 × Route m) :
    PhysicalSeeds m M × Option (Anchor.Cell × Anchor.Cell) × Option (ℕ × ℕ) ×
      (Fin (perfect (m-d.val/2)).size → ℝ) :=
  let loc := placement P V hε hε' p.tuple μ hμ weighted hn m
  (p.seed, Cuts.pathCells loc p.context s, Cuts.pathScales loc p.context s,
   p.monitor.forecastAt s d p.transcript)

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace PacketWitness
variable {x : Samples P V} {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m
local notation "trees" => pick P V k hε hε'

include ht

theorem arm_meeting {s : Fin 16 × Route m} (hs : Cuts.atMeeting s)
    (he : Placement.enabled (pkg).context.1 s) :
    Placement.enabled (pkg).context.1 (Cuts.otherSlot s) ∧
      (pkg).armReport s.2.1 s = (pkg).armReport s.2.1 (Cuts.otherSlot s) := by
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m ⟨ht.occurs,ht.arm_label he⟩
  let f := fun y => node P V hε hε' (pkg).tuple y m
  let d := heights P V μ hμ weighted
  obtain ⟨hen,hf,_⟩ := Cuts.meeting_all f d hn r hr (pkg).context ht.actual_monitor.1 α id
    ((src (pkg).tuple).2.getD (Turns.memory k 0)) ⟨s,he⟩ hs
  refine ⟨hen,Prod.ext rfl (Prod.ext (Cuts.meeting_cells f d hn r hr (pkg).context
    ht.actual_monitor.1 s hs he) (Prod.ext (ht.meeting_scales s hs he) ?_))⟩
  change (pkg).monitor.forecastAt s s.2.1 (pkg).transcript =
    (pkg).monitor.forecastAt (Cuts.otherSlot s) s.2.1 (pkg).transcript
  rw [ht.actual_monitor.2]
  exact hf

theorem arm_switch (d : Fin (Full.cap m)) (b : Bool)
    (he : Placement.enabled (pkg).context.1 (Cuts.switchUpSlot d b)) :
    Placement.enabled (pkg).context.1 (Cuts.switchDownSlot d b) ∧
      (pkg).armReport d (Cuts.switchUpSlot d b) = (pkg).armReport d (Cuts.switchDownSlot d b) := by
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m ⟨ht.occurs,ht.arm_label he⟩
  let f := fun y => node P V hε hε' (pkg).tuple y m
  let h := heights P V μ hμ weighted
  obtain ⟨hen,hf,_⟩ := Cuts.switch_all f h hn r hr (pkg).context ht.actual_monitor.1 α id
    ((src (pkg).tuple).2.getD (Turns.memory k 0)) d b he
  refine ⟨hen,Prod.ext rfl (Prod.ext (Cuts.switch_cells f h hn r hr (pkg).context
    ht.actual_monitor.1 d b he) (Prod.ext (ht.switch_scales d b he) ?_))⟩
  change (pkg).monitor.forecastAt (Cuts.switchUpSlot d b) d (pkg).transcript =
    (pkg).monitor.forecastAt (Cuts.switchDownSlot d b) d (pkg).transcript
  rw [ht.actual_monitor.2]
  exact hf

end PacketWitness

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

/-- Read an occupied arm from the parent, including its position in
the sampled tree. -/
theorem arm_edge (ht : 0 < T.count t) (hu : 0 < T.count u) (b : Bool)
    (he : t.port (Wire.side b) = u.port .source) {s : Fin 16 × Route m}
    (hs : Cuts.beforeMeeting s) (hen : Placement.enabled (kid).context.1 s) :
    Placement.enabled (pkg).context.1 (Cuts.upSlot s) ∧
    (pkg).height = (kid).height + 1 ∧ H.blockIndex t = H.blockIndex u / 2 ∧
    H.blockIndex u % 2 = Cuts.armBit (Cuts.upSlot s) ∧
    (kid).armReport s.2.1 s = (pkg).armReport s.2.1 (Cuts.upSlot s) ∧
    (pkg).monitor.readAt (kid).monitor (Cuts.upSlot s) ⟨s,hen⟩ (pkg).transcript =
      some ((kid).transcript ⟨s,hen⟩) := by
  obtain ⟨_,hw⟩ := H.witness t ht
  obtain ⟨_,hw'⟩ := H.witness u hu
  have hl := hw'.arm_label hen
  have hv := hw.join_verifier hw' b he hl
  obtain ⟨hh,hx⟩ := H.index_parent ht hu b he hl
  obtain ⟨hp,hc,hf,hr⟩ := hv.arm_step hs hen
  have hb := ((hv.arm.parent s hs).mp hen).2
  exact ⟨hp,hh,hx,(H.index_bit hu hl).symm.trans hb,
    Prod.ext (hw.join_seed hw' b he).symm
      (Prod.ext hc (Prod.ext (hw.join_scales hw' b he hl s hs hen) hf)),hr⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
