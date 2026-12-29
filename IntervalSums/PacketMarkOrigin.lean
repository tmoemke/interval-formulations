/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkData
public import IntervalSums.PacketRiskHeader
public import IntervalSums.PacketVerifierCells

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical leaf names at the source

At a full source the retained transcript describes the subdivision
on the sampled ranks. Agreement of the physical header with that of a
specified block pair thus suffices to identify its absolute leaf name.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision Anchor.Subdivision.Witness Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m M : ℕ} {Ω : Type} {k : Fin (Full.cap m)} (A : Origin M Ω k)
    (B : Origin M Unit k) (p : Policy) (x : Ω) (s : Scope k) (hs : s.K = univ)
    {w : ℕ → ℝ} (hw : Monotone w)

include hs hw in
theorem canonical_name (hh : A.H = B.H) (hz : w = B.z ())
    (hc : ∀ i, A.checked s (A.scan p s x) i (w ((perfect (m-k.val/2)).orderAt 0 i)))
    (i : Fin (perfect (m-k.val/2)).size) :
    A.nameAt s (A.scan p s x) i = B.actualName i := by
  subst w
  rw [A.scan_name s p x (by rw [hs]; exact mem_univ i)]
  obtain ⟨F,hF,_⟩ := A.replay_vector p x s hs hw hc
  rcases A with ⟨H,z,g,W,hA,a⟩
  rcases B with ⟨H',z',g',W',hB,b⟩
  change H = H' at hh
  subst H'
  change (⟨H,(W x).leaf (hA x) i⟩ : MarkName M k) = ⟨H,(W' ()).leaf (hB ()) i⟩
  apply congrArg (fun u => (⟨H,u⟩ : MarkName M k))
  rw [← (W x).name_full,← (W' ()).name_full]
  have h : ∃ V : Witness (z' ()) (D M k.val) (m-k.val/2) H.d H.f
      (perfect (m-k.val/2)).size (2^H.f) H.c,
      V.full (hB ()) = (W x).full (hA x) := ⟨F,hF⟩
  rw [← (W' ()).scale] at h
  obtain ⟨V,hV⟩ := h
  rw [Witness.unique V (W' ())] at hV
  rw [hV]

end
end IntervalSums.Upper.NamedKey.GridFit.Origin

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


local notation "placeAt" => fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m
local notation "site" => placement P V hε hε' (Packet.tuple (topP)) μ hμ weighted hn m

def blockMark {L : ℕ} (B C : Marks.Block) (h : ℕ) (s : PhysicalSeeds m M)
    (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)
    (f : Heights n I L) : MarkData M d :=
  (some (Cuts.blockCells f.weighted h B C (f.T h) d M),
    ((f.pairOrigin h B C d s).actualName i),
    B.mark (2^(m-d.val/2)) ((perfect (m-d.val/2)).orderAt 0 i + 1))

set_option maxHeartbeats 600000 in
theorem mark_start_pair (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) (dir : Option Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.sourceSlot d dir))
    (B : Marks.Block)
    (hh : Cuts.pathHeader site (topP).context (Cuts.sourceSlot d dir) =
      ((coords).pairOrigin levelAt (H.block t) B d (topP).seed).H)
    (hc : Cuts.pathCells site (topP).context (Cuts.sourceSlot d dir) =
      some (Cuts.blockCells weighted levelAt (H.block t) B ((coords).T levelAt) d M))
    (i : Fin (perfect (m-d.val/2)).size) :
    markStart levelAt (Cuts.sourceColor dir) d i H.ranks (topP).location =
      some (blockMark (H.block t) B levelAt (topP).seed d i coords) := by
  let c := Cuts.sourceColor dir
  have hs : source levelAt (src (topP).location.1) :=
    ⟨rfl,Option.isSome_iff_ne_none.mpr hl⟩
  rw [← (topP).source_slot] at hen hh hc
  have he : (topP).descent levelAt c d := hen
  rw [markStart,if_pos hs,Packet.markRead_eq,dif_pos he]
  unfold blockMark
  have hc' : (topP).endpoints levelAt c d =
      some (Cuts.blockCells weighted levelAt (H.block t) B ((coords).T levelAt) d M) := hc
  rw [hc']
  apply congrArg some
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ rfl
  obtain ⟨x,hw⟩ := H.witness t ht
  have h (j) := H.confirmed t ht he j
  unfold Packet.confirmed at h
  rw [hw.actual_monitor.2] at h
  change (topP).leafName levelAt c d i he = _
  unfold Packet.leafName
  rw [hw.actual_monitor.2]
  exact Origin.canonical_name ((topP).sourceData c d he)
    ((coords).pairOrigin levelAt (H.block t) B d (topP).seed)
    ((topP).sourcePolicy c d he) x _ ((topP).source_full c d he)
    (H.coords_mono t d) hh rfl h i

end VerifierTree
end
end IntervalSums.TurnRead.Physical
