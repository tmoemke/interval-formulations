/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification coordinate at a terminal slot

The selected physical origin in a descending slot reads the source block
of its ancestor. At a terminal tuple the requested coordinate therefore
agrees with the canonical mark of the sampled derivation, regardless of
the local word and shift witnessing that tuple.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw in
theorem down_coords (lo : Fin (n+1)) (hlo : lo.val = C.lo) (s : Fin 16 × Route m)
    (hs : Placement.enabled w.1 s) {t : Fin (m+1)} (ht : Route.level s.2 = some t) :
    ((placement node d hn).data w s.1 (Route.source s.2)).z ω =
      Anchor.Subdivision.coords (r.X.block (u+t.val) (r.X.index (u+t.val) lo))
        (m-s.2.1.val/2) (d.T (u+t.val)) := by
  obtain ⟨z,rfl⟩ := enabled_path node d hn r hr w hw s hs
  cases z with
  | inl a => cases ht
  | inr v =>
    change some v.level = some t at ht
    cases ht
    have hp := congrArg (fun A => A.z ()) (path_point node d hn r hr w hw (.inr v))
    let j := Paths.slot colors (.inr v)
    change ((placement node d hn).data w j.1 (Route.source j.2)).z ω =
      Anchor.Subdivision.coords (pathBlock colors r.cuts (.inr v)).source
        (m-v.k.val/2) (d.T (u+v.depth)) at hp
    have hx : r.X.index u lo = r.x := (r.X.mem_block r.occ lo).mp
      ⟨(hlo.trans r.cuts.left).ge,(hlo.trans r.cuts.left).le.trans (r.X.block _ _).nonempty⟩
    rw [(down_blocks r.cuts v).1] at hp
    rw [show v.level.val = v.depth from rfl,r.X.index_add,hx,← v.ancestor]
    exact hp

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


theorem down_coords {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)} (hen : (a).descent h b d)
    (hl : (a).height ≤ h) (hh : h - (a).height ≤ m) :
    ((a).monitor.data ((a).routeIndex h b d hen)).z x =
      Anchor.Subdivision.coords ((shifted P V x).block h
        ((shifted P V x).index h (src (a).tuple).1.lo))
        (m-d.val/2) ((heights P V μ hμ weighted).T h) := by
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' (a).tuple x m ⟨ht.occurs,ht.labeled hen⟩
  have g := Cuts.down_coords (fun y => node P V hε hε' (a).tuple y m) (heights P V μ hμ weighted)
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
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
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
        ∀ x, PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x u →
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
end IntervalSums.TurnRead.Physical
