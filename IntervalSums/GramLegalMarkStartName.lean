/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarkStart
public import IntervalSums.GramLegalDown

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replaying the absolute leaf names of a verification source

For each retained path it suffices to know that the new coordinate
lies in its cell. Replaying all these memberships on the common physical
header recovers the complete collection of leaf names. No information
about the comparison replies is required.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Upper.Uniform Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

namespace Tally

variable {m M : ℕ} {d : Fin (Full.cap m)}

def contains (N : Origin.MarkName M d) (y : ℝ) : Prop :=
  (Anchor.Subdivision.follow N.1.c N.2.path).Contains y

theorem leaf_contains (A : Origin M Unit d) (i : Fin (perfect (m-d.val/2)).size) :
    contains (A.actualName i) (A.z () ((perfect (m-d.val/2)).orderAt 0 i)) := by
  have hi := (perfect _).subset_kept univ (mem_univ i)
  have hc := (A.W ()).retained_contains (A.hz ()) hi
  rw [(A.W ()).retained_eq (A.hz ()) hi] at hc
  exact hc

theorem replay_name (A B : Origin M Unit d) (hh : A.H = B.H)
    (hc : ∀ i, contains (A.actualName i) (B.z () ((perfect (m-d.val/2)).orderAt 0 i)))
    (i : Fin (perfect (m-d.val/2)).size) :
    A.actualName i = B.actualName i := by
  rcases A with ⟨H,z,g,W,hA,a⟩
  rcases B with ⟨H',z',g',W',hB,b⟩
  change H = H' at hh
  subst H'
  change (⟨H,(W ()).leaf (hA ()) i⟩ : Origin.MarkName M d) = ⟨H,(W' ()).leaf (hB ()) i⟩
  apply congrArg (fun u => (⟨H,u⟩ : Origin.MarkName M d))
  rw [← (W ()).name_full,← (W' ()).name_full]
  have h : ∃ V : Anchor.Subdivision.Witness (z' ()) (D M d.val) (m-d.val/2) H.d H.f
      (perfect (m-d.val/2)).size (2^H.f) H.c, V.full (hB ()) = (W ()).full (hA ()) := by
    rw [← (W ()).scale]
    exact (W ()).replay (hA ()) (hB ()) hc
  rw [← (W' ()).scale] at h
  obtain ⟨V,hV⟩ := h
  rw [Anchor.Subdivision.Witness.unique V (W' ())] at hV
  rw [hV]

theorem pair_name_same {n H : ℕ} {I : Type} [Fintype I] (D : Heights n I H)
    (u : ℕ) {B C E : Marks.Block} (d : Fin (Full.cap m)) (b c : PhysicalSeeds m M)
    (he : Cuts.blockScales B C (D.T u) = Cuts.blockScales B E (D.T u))
    (i : Fin (perfect (m-d.val/2)).size) :
    (D.pairOrigin u B C d b).actualName i = (D.pairOrigin u B E d c).actualName i :=
  replay_name _ _ (D.pairHeader_same u d b he) (leaf_contains _) i

end Tally

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n}

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "D₀" => heights P V μ hμ mode
local notation "atSlot" => legalPlacement P V μ hμ mode hn m

variable (v : Choice P V k) (b : PhysicalSeeds m M)

local notation "u" => level P V v

theorem downName_terminal (j : (book).Key v b) (ξ : Legal (base P V k)) (hj : j = (book).pick ξ v b)
    (hξ : labelled P V v ξ) (s : Fin 16 × PatternRoles.Route m) (he : Placement.enabled j.1 s)
    (t : Fin (m+1)) (ht : PatternRoles.Route.level s.2 = some t)
    (i : Fin (perfect (m-s.2.1.val/2)).size) (hi : i ∈ ((routing P V v (j.1,b)).scope ⟨s,he⟩).K) :
    let R := legalRanks P V ξ
    let h := u + t.val
    Tally.contains (e.downName v b j s he i)
      (Anchor.Subdivision.coords (R.block h (R.index h (src v).1.lo))
        (m-s.2.1.val/2) ((D₀).T h) ((perfect (m-s.2.1.val/2)).orderAt 0 i)) := by
  subst j
  intro R h
  let w : Key n m M := (((book).pick ξ v b).1,b)
  let A := (atSlot v).data w s.1 (PatternRoles.Route.source s.2)
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ξ hξ
  have hc := Cuts.down_coords (legalNode P V m v) D₀ hn r hr w rfl (src v).1.lo rfl s he ht
  rw [hX] at hc
  rw [e.downName_pick v b ξ s he i hi]
  have hl := Tally.leaf_contains (A.point ξ) i
  exact (congrArg (fun z : ℕ → ℝ => Tally.contains ((A.point ξ).actualName i)
    (z ((perfect (m-s.2.1.val/2)).orderAt 0 i))) hc).mp hl

theorem downName_source (j : (book).Key v b) (ξ : Legal (base P V k)) (hj : j = (book).pick ξ v b)
    (hw : Tally.LocalKey μ hμ mode hn v (j.1,b))
    (R : RankData n V.H) {ω : Legal (base P V k)} (hv : labelled P V v ω)
    (hr : ∀ t, R.r t = TurnRead.rank ω.val t)
    (dir : Option Bool) (d : Fin (Full.cap m))
    (heq : ∀ a, dir = some a → Tally.width (skeleton j.1) d a = Tally.observed D₀ R v a)
    (he : Placement.enabled j.1 (Cuts.sourceSlot d dir))
    (hc : ∀ i, Tally.contains (e.downName v b j (Cuts.sourceSlot d dir) he i)
      (Anchor.Subdivision.coords (R.block u (R.index u (src v).1.lo)) (m-d.val/2) ((D₀).T u)
        ((perfect (m-d.val/2)).orderAt 0 i)))
    (i : Fin (perfect (m-d.val/2)).size) :
    let x := R.index u (src v).1.lo
    e.downName v b j (Cuts.sourceSlot d dir) he i =
      ((D₀).pairOrigin u (R.block u x) (R.block u (Cuts.dest x dir)) d b).actualName i := by
  subst j
  intro x
  let s := Cuts.sourceSlot d dir
  let w : Key n m M := (((book).pick ξ v b).1,b)
  let A := (atSlot v).data w s.1 (PatternRoles.Route.source s.2)
  let S₀ := (routing P V v w).scope ⟨s,he⟩
  have hs : S₀.K = univ := by
    change verificationSet id u (m-d.val/2) u ((src v).2.getD (Turns.memory k 0)) = _
    exact verification_start _ _ _ _
  have hn' (l : Fin (perfect (m-d.val/2)).size) :
      e.downName v b ((book).pick ξ v b) s he l = (A.point ξ).actualName l :=
    e.downName_pick v b ξ s he l (show l ∈ S₀.K by rw [hs]; exact mem_univ l)
  refine (hn' i).trans (Tally.replay_name _ _ (hw.down_site R hv hr dir d heq he).1 ?_ i)
  intro l
  rw [← hn' l]
  exact hc l

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
