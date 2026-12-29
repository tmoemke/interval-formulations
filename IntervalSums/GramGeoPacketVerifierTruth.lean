/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTruth
public import IntervalSums.GramGeoPacketVerifierHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Truth of the sampled source transcript
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

namespace Packet
variable (p : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (he : p.descent h b d)

def confirmed (i : Fin (perfect (m-d.val/2)).size) (x : ℝ) :=
  let j := p.routeIndex h b d he
  (p.monitor.data j).checked (p.monitor.scope j) (p.transcript j) i x

theorem down_seed :
    (p.monitor.data (p.routeIndex h b d he)).seed = p.seed d :=
  Placement.data_seed (placement P V p.tuple μ hμ weighted hn m) p.context
    b (PatternRoles.Route.source (p.downSlot h b d).2)

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

variable {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size} {x : ℝ}

local notation "a" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "c" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

include H

set_option maxHeartbeats 600000 in
theorem pull_step (hs : VerificationStep T h b d i t u) (hp : (a).carriesMark h d i)
    (he : (c).descent h b d) (hc : (c).confirmed h b d he i x) :
    (a).confirmed h b d hs.enabled i x := by
  obtain ⟨_,ht⟩ := H.witness t hs.parent
  obtain ⟨_,hu⟩ := H.witness u hs.child
  obtain ⟨bit,hedge⟩ := hs.edge
  have hh := ht.join_header hu bit hedge (hu.labeled he)
  have hnxt := (a).next_slot h b d (c) hs.height ((a).carries_depth hp).1
  obtain ⟨hi,_,hj⟩ := Cuts.continues_child ((a).down_continues hp)
  rw [hnxt] at hi hj
  have hh' := hh ((c).downSlot h b d) hi he
  rw [hj] at hh'
  let j := (a).routeIndex h b d hs.enabled
  let l := (c).routeIndex h b d he
  obtain ⟨_,hr⟩ := hs.read
  obtain ⟨hz,hz'⟩ := Watch.readAt_point (D:=(a).monitor) (D':=(c).monitor)
    j l rfl rfl (z:=(a).transcript) (w:=(c).transcript l) hr
  refine Point.read_checked ((a).monitor.data j) ((c).monitor.data l)
    ((a).monitor.scope j) ((c).monitor.scope l) hz hz' hh'.symm ?_ ((c).mark_mem he hs.carry) hc
  exact ((a).down_seed h b d hs.enabled).trans
    ((congrFun (ht.join_seed hu bit hedge) d).trans ((c).down_seed h b d he).symm)

theorem pull (hs : Relation.ReflTransGen (VerificationStep T h b d i) t u)
    (he : (c).descent h b d) (hc : (c).confirmed h b d he i x)
    (hp : (a).carriesMark h d i) (hen : (a).descent h b d) :
    (a).confirmed h b d hen i x := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc
  | head hs _ ih => exact H.pull_step hs hp hs.read.choose (ih hs.carry hs.read.choose)

variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2

include ht hen

/-- The selected source descriptor contains the sampled mark. Every
stable comparison at that mark answers the sampled coordinate truthfully. -/
theorem confirmed (i : Fin (perfect depth).size) :
    (topP).confirmed levelAt b d hen i
      (Anchor.Subdivision.coords (H.block t) depth ((heights P V μ hμ weighted).T levelAt)
        ((perfect depth).orderAt 0 i)) := by
  obtain ⟨_,hw⟩ := H.witness t ht
  have h₀ : (topP).carriesMark levelAt d i :=
    Or.inl ⟨rfl,Option.isSome_iff_ne_none.mpr (hw.labeled hen)⟩
  obtain ⟨u,hu,hp,_,_,he,hmem,hcoord⟩ := H.terminal_coords t ht hen i
  obtain ⟨y,hy⟩ := H.witness u hu
  refine H.pull hp he ?_ h₀ hen
  rw [← hcoord y hy]
  let j := u.2.2.2.2.routeIndex levelAt b d he
  unfold Packet.confirmed
  rw [hy.actual_monitor.2]
  exact Origin.scan_checked _ _ (u.2.2.2.2.monitor.policy j) y hmem

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
