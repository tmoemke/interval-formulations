/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodec

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error of the coded endpoint tests on physical sites

The site charge compares the actual public cells with membership
in the physical source. It is exactly the loss of the two searches.
-/
namespace IntervalSums.TurnRead.Physical.Direct.Site
open Finset Classical Upper Upper.Uniform Upper.NamedKey.ExpandedPositions Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I Ω : Type} [Fintype I]
    (G : Site n H m) (D : Heights n I H) (α : I → ℝ) (s : CoverSeed n m)
    (M : ℕ) (R : RankData n H)

theorem cover_depth (hg : G.Realized R) (hm : 0 < m) : G.d.val/2 < m := by
  have he := hg.2.2.2.2
  cases h : G.dir with
  | none =>
    rw [h] at he
    rw [he.1]
    simpa [NamedKey.PatternRoles.singleton] using hm
  | some b =>
    rw [h] at he
    exact he.2.1

theorem rule_certified_false (hg : G.Realized R) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) (t : ℕ) :
    Anchor.Certified (D.T G.h.val)
      ((EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M)).1
      ((EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M)).2 t ↔
      (G.sketch D α).admit ((G.sketch D α).estimate s G.coverLower)
        ((G.sketch D α).estimate s G.coverUpper) t :=
  G.rule_certified D α s M R hg (by intro; simp [Heights.T,hw]) hn hu (G.cover_depth R hg hm) t

def codedMismatch (t : ℕ) : Prop :=
  let b := (EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M)
  ¬ (Anchor.Certified (D.T G.h.val) b.1 b.2 t ↔ G.lo.val ≤ t ∧ t ≤ G.hi.val)

def codedLoss :=
  ∑ j : I × Bool, if D.levels.height j.1 = G.h.val ∧ G.codedMismatch D α s M (D.anchor j)
    then |α j.1| else 0

theorem codedLoss_eq (hg : G.Realized R) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    G.codedLoss D α s M = G.sketchLoss D α s := by
  refine sum_congr rfl fun j _ => ?_
  have he : G.codedMismatch D α s M (D.anchor j) ↔
      (G.sketch D α).mismatch G.coverLower.val G.coverUpper.val
        ((G.sketch D α).estimate s G.coverLower) ((G.sketch D α).estimate s G.coverUpper)
        (D.anchor j) := by
    unfold codedMismatch Incidences.mismatch
    dsimp only
    rw [G.rule_certified_false D α s M R hg hw hn hu hm]
    simp only [coverLower,coverUpper,Nat.lt_succ_iff]
  simp only [show (G.sketch D α).cut j = D.anchor j from rfl,← he]
  by_cases hh : D.levels.height j.1 = G.h.val <;>
    simp [sketch,physicalCover,Uniform.cover,hh]

theorem signed_coded_loss [Fintype Ω] (m M : ℕ) (D : Heights n I H) (α : I → ℝ)
    (X : Ω → RankData n H) (p : Ω → ℝ) (ht : ∑ ω, p ω = 1)
    (hp : Positive p (coverRows m D X)) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ s : CoverSeed n m, eval p (fun ω =>
      ∑ G : Site n H m, if G.Realized (X ω) then G.codedLoss D α s M else 0) ≤
        480 / (2:ℝ)^m * Grid.total α := by
  obtain ⟨s,hs⟩ := signed_loss_bound m D α X p ht hp
  refine ⟨s,le_trans (le_of_eq ?_) hs⟩
  refine congrArg (eval p) (funext fun ω => sum_congr rfl fun G _ => ?_)
  split
  · rename_i hg
    exact G.codedLoss_eq D α s M (X ω) hg hw hn hu hm
  rfl

end
end IntervalSums.TurnRead.Physical.Direct.Site

