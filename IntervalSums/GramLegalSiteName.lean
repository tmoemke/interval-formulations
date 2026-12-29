/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local gate for a single verifier

An occupied block, direction and distance determine at most one
realized site. Its record exists exactly when the distance agrees with
the turn memory, is retained and has an occupied destination.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Tally
open Classical Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Direct Comparison.Pivot.Band
  Anchor.Subdivision.Witness

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

noncomputable section

variable {n H m M : ℕ} {I Ω : Type} [Fintype I] (R : Ω → RankData n H) (x : Ω)
    (D : Heights n I H) (h : Fin (H+1)) (dir : Option Bool) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) (b : PhysicalSeeds m M) (z : ℕ)

def siteName (Q : RankData n H) (D : Heights n I H) (h : ℕ) (dir : Option Bool)
    (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)
    (b : PhysicalSeeds m M) (z : ℕ) : PacketPlan.VerifierName M d :=
  let B := Q.block h z
  let C := Q.block h (Cuts.dest z dir)
  (some (Cuts.blockCells D.weighted h B C (D.T h) d M),
    (D.pairOrigin h B C d b).actualName i,b)

omit [Fintype I] in
private theorem site_geometry {Q : RankData n H} {G : Site n H m} (hr : G.Realized Q) :
    G.d = Site.range H m G.h.val (G.src Q) G.dir ∧ G.dst Q = Cuts.dest (G.src Q) G.dir := by
  obtain ⟨_,_,_,_,ha⟩ := hr
  cases hd : G.dir with
  | none =>
    rw [hd] at ha
    exact ⟨ha.1,ha.2.symm⟩
  | some a =>
    rw [hd] at ha
    obtain ⟨_,_,hne,he⟩ := ha
    have hne' : if !a then G.src Q + 1 = G.dst Q else G.dst Q + 1 = G.src Q := by
      cases a <;> exact hne
    exact ⟨he.trans (PatternRoles.lookup_opposite H m G.h.val hne),(Cuts.dest_eq hne').symm⟩

theorem siteName_iff (hz : z ∈ (R x).occupied h.val) (u : PacketPlan.VerifierName M d) :
    (d = Site.range H m h.val z dir ∧ Site.retained dir d ∧ Cuts.present (R x) h.val z dir ∧
      u = siteName (R x) D h.val dir d i b z) ↔
    ∃ G : Site n H m, MarkPool.group G = (h,dir,d) ∧ G.Realized (R x) ∧ z = G.src (R x) ∧
      let a := (G.pair M R x b).mark D h.val d i
      u = (a.1,a.2.1,b) := by
  constructor
  · rintro ⟨hd,hr,hp,rfl⟩
    let G := Site.make (R x) h z dir d
    have ha : G.atBlock (R x) h.val z dir :=
      Site.make_atBlock (R x) _ _ _ _ (Nat.le_of_lt_succ h.isLt) hz hd hr hp
    refine ⟨G,rfl,ha.1,ha.2.2.2.symm,?_⟩
    have he : G.dst (R x) = Cuts.dest z dir := by
      rw [(site_geometry ha.1).2,ha.2.2.2,ha.2.1]
    simp only [Site.pair,ha.2.2.2,he]
    rfl
  · rintro ⟨G,hg,hr,rfl,hu⟩
    obtain ⟨eh,ed,ek⟩ := (show G.h = h ∧ G.dir = dir ∧ G.d = d by
      simpa only [MarkPool.group,Prod.mk.injEq] using hg)
    subst h dir d
    obtain ⟨hd,he⟩ := site_geometry hr
    obtain ⟨hr',hp,_⟩ := Site.atBlock_spec (R x) G _ _ _ _ hd ⟨hr,rfl,rfl,rfl⟩
    refine ⟨hd,hr',hp,hu.trans ?_⟩
    simp only [Site.pair,he]
    rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.Tally
