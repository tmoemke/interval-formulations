/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierCoordinates
public import IntervalSums.GramGeoPacketVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification coordinate at a terminal slot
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

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace PacketWitness
variable {x : Legal (TurnRead.base P V k)} {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
local notation "a" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "site" => placement P V (Packet.tuple (a)) μ hμ weighted hn m
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

include ht

theorem down_coords {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)} (hen : (a).descent h b d)
    (hl : (a).height ≤ h) (hh : h - (a).height ≤ m) :
    ((a).monitor.data ((a).routeIndex h b d hen)).z x =
      Anchor.Subdivision.coords ((legalRanks P V x).block h
        ((legalRanks P V x).index h (src (a).tuple).1.lo))
        (m-d.val/2) ((heights P V μ hμ weighted).T h) := by
  obtain ⟨r,hr,hX⟩ := legal_selected P V m (a).tuple x ⟨ht.occurs,ht.labeled hen⟩
  have g := Cuts.down_coords (fun y => legalNode P V m (a).tuple y) (heights P V μ hμ weighted)
    hn r hr (a).context ht.actual_monitor.1 (src (a).tuple).1.lo rfl ((a).downSlot h b d) hen
    (t:=⟨min (h-(a).height) m, by omega⟩) rfl
  have hh' : (src (a).tuple).1.level.val + min (h-(a).height) m = h := by
    change (a).height + min (h-(a).height) m = h
    omega
  rw [hX,hh'] at g
  exact g

end PacketWitness

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2

include ht hen

/-- A terminal slot still requests the tested pivot. Its selected origin,
for every witness in this packet, measures the sampled absolute mark. -/
theorem terminal_coords (i : Fin (perfect depth).size) :
    ∃ u, 0 < T.count u ∧ Relation.ReflTransGen (VerificationStep T levelAt b d i) t u ∧
      u.2.2.2.2.endpoints levelAt b d = (topP).endpoints levelAt b d ∧
      CanonicalSite id levelAt i (H.block t) u.2.2.2.2.tuple ∧
      ∃ he : u.2.2.2.2.descent levelAt b d,
        i ∈ (u.2.2.2.2.monitor.scope (u.2.2.2.2.routeIndex levelAt b d he)).K ∧
        ∀ x, PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x u →
          (u.2.2.2.2.monitor.data (u.2.2.2.2.routeIndex levelAt b d he)).z x
            ((perfect depth).orderAt 0 i) =
          Anchor.Subdivision.coords (H.block t) depth ((heights P V μ hμ weighted).T levelAt)
            ((perfect depth).orderAt 0 i) := by
  obtain ⟨u,hu,hp,hc,hs,he,hmem⟩ := H.terminal t ht hen i
  have ha : depth ≤ k := (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hk)
  refine ⟨u,hu,hp,hc,hs,he,hmem,?_⟩
  intro x hw
  obtain ⟨h₁,h₂⟩ := u.2.2.2.2.carries_depth (h:=levelAt) (d:=d) (i:=i) hs.1.1
  rw [hw.down_coords he h₁ (h₂.le.trans (Nat.sub_le _ _))]
  exact congrArg ((heights P V μ hμ weighted).T levelAt)
    ((site_mark (hw.site_of_witness hs.1) ha).symm.trans (site_mark hs ha))

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
