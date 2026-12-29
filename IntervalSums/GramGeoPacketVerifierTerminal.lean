/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTerminal
public import IntervalSums.GramGeoPacketVerifierPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recover a physical mark of the sampled source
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

theorem actual_monitor :
    (a).context.1 = (site).choose M x ∧ (a).transcript = (a).monitor.actual x := by
  have hp : ((cat).atKey trees (a).tuple (a).seed (a).key).mass x ≠ 0 := by
    rw [ht.key]
    exact at_pick P V μ hμ weighted hn α (a).seed x _ ht.occurs
  obtain ⟨⟨_,he⟩,hz⟩ := (present_iff P V μ hμ weighted hn α
    (a).tuple (a).context (a).transcript x).mp hp
  exact ⟨he,hz⟩

theorem labeled {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)} (hen : (a).descent h b d) :
    (src (a).tuple).2 ≠ none :=
  (here_of_slot P V μ hμ weighted hn (a).tuple (a).context x
    ht.actual_monitor.1 ((a).routeIndex h b d hen)).2

theorem site_of_witness {h e : ℕ} {i : Fin (perfect e).size}
    (hv : verifies id h (rankTest e h i) (a).tuple) :
    CanonicalSite id h i ((legalRanks P V x).block h
      ((legalRanks P V x).index h (src (a).tuple).1.lo)) (a).tuple := by
  exact canonical_site x.property (fun _ => rfl) ht.occurs hv

end PacketWitness

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

def block (t : fullTuple) : Marks.Block :=
  H.ranks.block t.2.2.2.2.height
    (H.ranks.index t.2.2.2.2.height (src t.2.2.2.2.tuple).1.lo)

variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2

include ht hen

theorem terminal (i : Fin (perfect depth).size) :
    ∃ u, 0 < T.count u ∧ Relation.ReflTransGen (VerificationStep T levelAt b d i) t u ∧
      u.2.2.2.2.endpoints levelAt b d = (topP).endpoints levelAt b d ∧
      CanonicalSite id levelAt i (H.block t) u.2.2.2.2.tuple ∧
      ∃ he : u.2.2.2.2.descent levelAt b d,
        i ∈ (u.2.2.2.2.monitor.scope (u.2.2.2.2.routeIndex levelAt b d he)).K := by
  obtain ⟨_,hw⟩ := H.witness t ht
  have hl := hw.labeled hen
  have hc : (topP).carriesMark levelAt d i := Or.inl ⟨rfl,Option.isSome_iff_ne_none.mpr hl⟩
  obtain ⟨u,hu,hp,he,hc',hl',hr',hv⟩ := H.finish t ht hen hc
  have site := canonical_site H.projected H.ranks_eq (H.occupied u hu) hv
  obtain ⟨_,_,_,ha⟩ := canonical_subtree H.projected H.ranks_eq (H.occupied t ht) hl
  obtain ⟨_,_,hvalid,_⟩ := canonical_subtree H.projected H.ranks_eq (H.occupied u hu)
    (by rcases hv.1 with h|⟨_,hb,_⟩
        · exact Option.isSome_iff_ne_none.mp h.2
        · rw [hb]; simp)
  have hlo := (Ordinary.node_rectangle (forget_valid hvalid)).1
  have hh := (ha.fibre (src u.2.2.2.2.tuple).1.lo).mpr
    ⟨hl',Nat.lt_succ_of_le (hlo.trans hr')⟩
  change H.ranks.index levelAt _ = _ at hh
  rw [hh] at site
  exact ⟨u,hu,hp,hc',site,he,u.2.2.2.2.mark_mem he hv.1⟩

/-- Agreement of the true sampled source mark, the cut of the terminal
tuple, and the coordinate in every local witness of that terminal. -/
theorem terminal_mark (i : Fin (perfect depth).size) :
    ∃ u, 0 < T.count u ∧ Relation.ReflTransGen (VerificationStep T levelAt b d i) t u ∧
      u.2.2.2.2.endpoints levelAt b d = (topP).endpoints levelAt b d ∧
      (∃ he : u.2.2.2.2.descent levelAt b d,
        i ∈ (u.2.2.2.2.monitor.scope (u.2.2.2.2.routeIndex levelAt b d he)).K) ∧
      verifies id levelAt (rankTest depth levelAt i) u.2.2.2.2.tuple ∧
      cut id levelAt (rankTest depth levelAt i) u.2.2.2.2.tuple =
        (H.block t).mark (2^depth) ((perfect depth).orderAt 0 i + 1) ∧
      ∀ x, PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x u →
        ((legalRanks P V x).block levelAt
          ((legalRanks P V x).index levelAt (src u.2.2.2.2.tuple).1.lo)).mark
            (2^depth) ((perfect depth).orderAt 0 i + 1) =
          (H.block t).mark (2^depth) ((perfect depth).orderAt 0 i + 1) := by
  obtain ⟨u,hu,hp,hc,hs,hmem⟩ := H.terminal t ht hen i
  have ha : depth ≤ k := (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hk)
  have he := site_mark hs ha
  refine ⟨u,hu,hp,hc,hmem,hs.1,he,?_⟩
  intro x hw
  exact (site_mark (hw.site_of_witness hs.1) ha).symm.trans he

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
