/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawCompare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical pair data at selected arguments

The comparison policy sees the source and target blocks at their
actual sampled indices. For an absent argument, both scores ignore
the corresponding label.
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
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

namespace Packet
variable (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (R : RankData n V.H) (p : Pattern) (z : Z) (b : Bool)

def rawAt :=
  let x := a.rawPair R z b
  (coords).rawLabel a.height x.src x.dst (a.forecastDistance p b) M
    (endpointCut P z b).val (a.bandCount p)

def ambiguityCharge : ℝ :=
  match a.selection z b with
  | none => 0
  | some c =>
    let d := if c then distances P V m a.tuple a.height b else PatternRoles.singleton m
    2 / (2:ℝ)^(m-d.val/2) * ((a.rawPair R z b).ambiguous
      coords a.height d (endpointCut P z b).val : ℝ)

def coarseCharge : ℝ :=
  if hp : a.selection z ≠ fun _ => none then 2 / (2:ℝ)^(a.bandCount ⟨a.selection z,hp⟩)
  else 0

theorem ambiguityCharge_nonneg : 0 ≤ a.ambiguityCharge R z b := by
  unfold ambiguityCharge
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (Nat.cast_nonneg _)

theorem coarseCharge_nonneg : 0 ≤ a.coarseCharge z := by
  unfold coarseCharge
  split <;> positivity

theorem rawCharge_active (hp : a.selection z = p.val) (hb : p.val b ≠ none) :
    let d := a.forecastDistance p b
    a.rawCharge R z b = 2 / (2:ℝ)^(m-d.val/2) *
      (a.rawPair R z b).disagreements coords a.height d (forecastDir p b) α
        (endpointCut P z b).val := by
  dsimp only [rawCharge,forecastDir,forecastDistance,distance]
  rw [hp]
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hb
  rw [hc]
  cases c <;> rfl

theorem ambiguityCharge_active (hp : a.selection z = p.val) (hb : p.val b ≠ none) :
    let d := a.forecastDistance p b
    a.ambiguityCharge R z b = 2 / (2:ℝ)^(m-d.val/2) *
      ((a.rawPair R z b).ambiguous coords a.height d (endpointCut P z b).val : ℝ) := by
  dsimp only [ambiguityCharge,forecastDistance,distance]
  rw [hp]
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hb
  rw [hc]
  cases c <;> rfl

theorem coarseCharge_active (hp : a.selection z = p.val) :
    a.coarseCharge z = 2 / (2:ℝ)^(a.bandCount p) := by
  have hn : a.selection z ≠ fun _ => none := hp.symm ▸ p.property
  rw [coarseCharge,dif_pos hn,show (⟨a.selection z,hn⟩ : Pattern) = p from Subtype.ext hp]

theorem rawUpper : a.bandCount p ≤ m - (a.forecastDistance p b).val/2 :=
  upper (distances P V m a.tuple) a.height (0,p,0) b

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



local notation "owner" => src (Packet.tuple (topP))

include ht

theorem raw_eq {z : Z} (hz : (topP).targets z) (p : Pattern)
    (hp : (topP).selection z = p.val) :
    rawPayoff P V μ hμ weighted m M H.ranks z ((topP).selection z) =
      Target.payoff P (Scale.levels P V) p (2^(topP).bandCount p) z
        ((topP).targetLabel H.ranks p z)
        ((topP).rawAt H.ranks p z false) ((topP).rawAt H.ranks p z true) := by
  have hn : (topP).selection z ≠ fun _ => none := hp.symm ▸ p.property
  have hh : RankData.level P (Scale.levels P V) z = levelAt := hz.2.1
  rw [rawPayoff,dif_pos hn,show (⟨(topP).selection z,hn⟩ : Pattern) = p from Subtype.ext hp]
  dsimp only [Packet.rawAt,Packet.rawPair,Packet.targetLabel]
  rw [hh,H.actual_index ht hz,H.forecast_bands t ht hz.1 p,
    H.forecast_distance t ht hz.1 p,H.forecast_distance t ht hz.1 p]

theorem selected_index {z : Z} (hz : (topP).targets z) (p : Pattern)
    (hp : (topP).selection z = p.val) (b : Bool) (hb : p.val b ≠ none) :
    H.ranks.index levelAt (endpointCut P z b) = Cuts.requestIndex (H.blockIndex t) p b := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hb
  have he : (topP).selection z b = some c := by rw [hp,hc]
  rw [Cuts.requestIndex,hc]
  cases c
  · exact ((H.self_iff ht hz b).mp he).2.1
  have h := ((H.neighbor_iff ht hz b).mp he).2.2.1
  simp only [if_true]
  split_ifs at * <;> omega

set_option maxHeartbeats 600000 in
theorem selected_proxy {z : Z} (hz : (topP).targets z) (hnz : weight z ≠ 0)
    (p : Pattern) (hp : (topP).selection z = p.val) (b : Bool) (hb : p.val b ≠ none) :
    (topP).proxyLabel p b z =
      ((topP).rawPair H.ranks z b).prediction coords levelAt ((topP).forecastDistance p b)
        (Packet.forecastDir p b) α (endpointCut P z b).val ((topP).bandCount p)
        ((topP).rawUpper p b) := by
  have hs : (topP).startsAt weight p z :=
    ((topP).startsAt_iff weight z p).mpr ⟨hz.1,hnz,hz.2.1,hp,hz.2.2⟩
  have hc : (coords).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
  rw [H.proxy_label t ht hs b,hc]
  refine Eq.trans ((coords).pairLabel_congr H.ranks (topP).seed α levelAt (H.blockIndex t)
    p b _ (Cuts.request_upper ..) ((topP).rawUpper p b)
    (H.forecast_distance t ht hz.1 p b).symm (H.forecast_bands t ht hz.1 p).symm) ?_
  unfold Packet.rawPair
  rw [H.actual_index ht hz,H.selected_index t ht hz p hp b hb]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
