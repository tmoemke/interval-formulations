/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierHeader
public import IntervalSums.PacketVerifierCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Truth of the sampled source transcript

Every pivot is checked against the actual sampled rank mark at its
own terminal tuple. Pulling that check back through the occupied
descending route verifies all the source's comparisons at this pivot.
The source packet and terminal packet may be witnessed by unrelated
words and shifts.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Watch
open Classical GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem readAt_point {m e P : ℕ} {Y Y' Ω : Type}
    {D : Watch m e P Ω Y} {D' : Watch m e P Ω Y'} (j : Y) (j' : Y')
    {s : Fin e × Route m} (hs : D.slot j = s)
    (hk : (D.slot j).2.1 = (D'.slot j').2.1) {z : D.Transcript}
    {w : (D'.data j').Trace (D'.scope j')}
    (hr : D.readAt D' s j' z = some w) :
    ∃ ht : Point.smaller hk (D.scope j) (D'.scope j'),
      Point.read (D.data j) (D'.data j') hk (D.scope j) (D'.scope j') ht (z j) = some w := by
  have ha : ∃ y, D.slot y = s := ⟨j,hs⟩
  have he := D.slot.injective (ha.choose_spec.trans hs.symm)
  subst j
  simp only [readAt,dif_pos ha,dif_pos hk] at hr
  split at hr
  · rename_i ht
    exact ⟨ht,hr⟩
  contradiction

end
end IntervalSums.Upper.NamedKey.PatternRoles.Watch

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


namespace Packet
variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)
    (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (he : p.descent h b d)

def confirmed (i : Fin (perfect (m-d.val/2)).size) (x : ℝ) :=
  let j := p.routeIndex h b d he
  (p.monitor.data j).checked (p.monitor.scope j) (p.transcript j) i x

theorem down_seed :
    (p.monitor.data (p.routeIndex h b d he)).seed = p.seed d :=
  Placement.data_seed (placement P V hε hε' p.tuple μ hμ weighted hn m) p.context
    b (PatternRoles.Route.source (p.downSlot h b d).2)

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)


variable {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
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

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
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
end IntervalSums.TurnRead.Physical
