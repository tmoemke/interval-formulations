/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Each anchor pays for at most two physical sites

The endpoints of a realized block are its full rank fibre. Thus an
eligible anchor determines the source, and the direction determines
the destination. This argument handles repeated ranks as well.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]



def anchorPos (D : Heights n I H) (j : I × Bool) :=
  if j.2 then (D.query j.1).b else (D.query j.1).a

namespace Site
variable (G : Site n H m) (R : RankData n H) (D : Heights n I H) (M : ℕ) (j : I × Bool)

/-- Policy eligibility does not depend on the objective. -/
def grant :=
  G.Realized R ∧ (G.policy D M (fun _ => 1)).α j ≠ 0

theorem grant_source (hg : G.grant R D M j) :
    D.levels.height j.1 = G.h.val ∧ (G.dir = none ∨ G.dir = some j.2) ∧
      R.index G.h.val (anchorPos D j) = G.src R := by
  let B := R.block G.h.val (G.src R)
  have hlo : G.lo.val ≤ G.hi.val := by
    rw [← hg.1.1,← hg.1.2.1]
    exact B.nonempty
  have hc := ShortHeader.placed M (G.d,0,0) (span := G.span D)
    ((D.start G.h.val).ge.trans ((D.separated G.h.val).strict.monotone (Nat.zero_le G.lo.val)))
    ((D.separated G.h.val).strict.monotone (hlo.trans (Nat.le_succ G.hi.val)))
  have ha := D.policy_sound G.h.val (fun _ => 1) G.dir hc.1 hc.2 j hg.2
  have hj : D.anchor j = (anchorPos D j).val := by
    rcases j with ⟨i,_|_⟩ <;> rfl
  refine ⟨ha.1,ha.2.1,(R.mem_block (R.index_mem _ G.lo) _).mp ?_⟩
  change B.lo ≤ _ ∧ _ ≤ B.hi
  rw [← hj,show B.lo = _ from hg.1.1,show B.hi = _ from hg.1.2.1]
  exact ha.2.2

theorem grant_unique {F : Site n H m} (hg : G.grant R D M j) (hf : F.grant R D M j)
    (hd : G.dir = F.dir) : G = F := by
  obtain ⟨hl,_,hs⟩ := G.grant_source R D M j hg
  obtain ⟨hl',_,hs'⟩ := F.grant_source R D M j hf
  have he := hl.symm.trans hl'
  have hu : G.src R = F.src R := by rw [← hs,← hs',he]
  have hp := hg.1.2.2.2.2
  have hp' := hf.1.2.2.2.2
  rw [hd,he,hu] at hp
  have hc : G.d = F.d ∧ G.dst R = F.dst R := by
    cases e : F.dir with
    | none =>
      rw [e] at hp hp'
      exact ⟨hp.1.trans hp'.1.symm,hp.2.symm.trans hp'.2⟩
    | some b =>
      rw [e] at hp hp'
      have h := hp.2.2.1
      have h' := hp'.2.2.1
      have hh : G.dst R = F.dst R := by
        cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;> omega
      exact ⟨by rw [hp.2.2.2,hp'.2.2.2,hh],hh⟩
  apply Site.ext (Fin.ext he) hd hc.1
  · exact Fin.ext (by rw [← hg.1.1,← hf.1.1,he,hu])
  · exact Fin.ext (by rw [← hg.1.2.1,← hf.1.2.1,he,hu])
  · exact Fin.ext (by rw [← hg.1.2.2.1,← hf.1.2.2.1,he,hc.2])
  · exact Fin.ext (by rw [← hg.1.2.2.2.1,← hf.1.2.2.2.1,he,hc.2])

end Site
end
end IntervalSums.TurnRead.Physical.Direct
