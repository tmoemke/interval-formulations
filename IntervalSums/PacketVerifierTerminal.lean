/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recover a physical mark of the sampled source

Follow a threshold to its occupied terminal tuple. The local witness
and the projected derivation can have different ranks. They nevertheless
agree on the tested mark, because both read it from the same terminal
tuple cut. Its verification transcript is present at that slot.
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

theorem tracks (k : ℕ) : Tracks (rules k) id := fun _ _ _ _ _ _ _ h => h

theorem site_mark {a h : ℕ} {i : Fin (perfect a).size} {v : Choice P V k} {B : Marks.Block}
    (hs : CanonicalSite id h i B v) (ha : a ≤ k) :
    cut id h (rankTest a h i) v = B.mark (2^a) ((perfect a).orderAt 0 i + 1) := by
  obtain ⟨hv,Y,r,j,rfl,hy,hc,hm,rfl⟩ := hs
  have he : (perfect a).orderAt 0 i + 1 ≤ 2^a := by
    have hu : (perfect a).orderAt 0 i < (perfect a).size := (rankEquiv (perfect a) i).isLt
    have hs := perfect_size a
    omega
  exact verified_mark id h (tracks k) hy hc hm ha he hv

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace PacketWitness
variable {x : Samples P V} {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
local notation "a" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "site" => placement P V hε hε' (Packet.tuple (a)) μ hμ weighted hn m
local notation "trees" => pick P V k hε hε'

include ht

theorem actual_monitor :
    (a).context.1 = (site).choose M x ∧ (a).transcript = (a).monitor.actual x := by
  have hp : ((cat).atKey trees (a).tuple (a).seed (a).key).mass x ≠ 0 := by
    rw [ht.key]
    exact at_pick P V hε hε' μ hμ weighted hn α raw (a).seed x _ ht.occurs
  obtain ⟨⟨_,he⟩,hz⟩ := (present_iff P V hε hε' μ hμ weighted hn α
    (a).tuple (a).context raw (a).transcript x).mp hp
  exact ⟨he,hz⟩

theorem labeled {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)} (hen : (a).descent h b d) :
    (src (a).tuple).2 ≠ none :=
  (here_of_slot P V hε hε' μ hμ weighted hn (a).tuple (a).context x
    ht.actual_monitor.1 ((a).routeIndex h b d hen)).2

theorem site_of_witness {h e : ℕ} {i : Fin (perfect e).size}
    (hv : verifies id h (rankTest e h i) (a).tuple) :
    CanonicalSite id h i ((shifted P V x).block h
      ((shifted P V x).index h (src (a).tuple).1.lo)) (a).tuple := by
  have hy := (TurnRead.exact P V k hε hε' x.1.property x.2).choose_spec
  exact canonical_site hy.1 (fun j => (hy.2.2 j).symm) ht.occurs hv

end PacketWitness

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

def block (t : fullTuple) : Marks.Block :=
  H.ranks.block t.2.2.2.2.height
    (H.ranks.index t.2.2.2.2.height (src t.2.2.2.2.tuple).1.lo)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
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
      ∀ x, PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x u →
        ((shifted P V x).block levelAt
          ((shifted P V x).index levelAt (src u.2.2.2.2.tuple).1.lo)).mark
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
end IntervalSums.TurnRead.Physical
