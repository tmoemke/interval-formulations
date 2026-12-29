/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformDirectSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous raw measurements at realized sites

A fixed finite list of sites has a joint physical reply on a fibre
where all of them are realized. The raw cuts are recorded by position
index. Every policy on this fibre can be chosen after the table is fixed.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m M : ℕ} {I Ω B : Type} [Fintype I] [Fintype B]
    (D : Heights n I H) (X : Ω → RankData n H) (seed : PhysicalSeeds m M)
    (G : B → Site n H m) (hg : ∀ b ω, (G b).Realized (X ω))

variable (M) in
abbrev Slice :=
  ∀ b, Origin.SmallRaw n (G b).d M ((G b).Header D M)

def jointOrigin (b : B) : Origin M Ω (G b).d :=
  Origin.join (fun ω => (G b).data D M X ⟨ω,hg b ω⟩) (seed (G b).d)

omit [Fintype B] in
theorem joint_point (b : B) (ω : Ω) :
    (jointOrigin D X seed G hg b).point ω = (G b).actual D M X ω seed :=
  (G b).point D M X ⟨ω,hg b ω⟩ seed

def sliceEntries (ω : Ω) (e : Slice M D G) :=
  Origin.rawProduct (jointOrigin D X seed G hg) ω
    (fun b => Origin.restoreRaw (D.T (G b).h.val) (e b))

theorem slice_nonneg (ω : Ω) (e : Slice M D G) :
    0 ≤ sliceEntries D X seed G hg ω e :=
  Origin.rawProduct_nonneg _ _ _

omit [Fintype B] in
private theorem indices (b : B) (ω : Ω) (i : ℕ) :
    ∃ t : Fin (n+2), D.T (G b).h.val t.val = (jointOrigin D X seed G hg b).z ω i := by
  have hh := congrArg (fun A : Origin M Unit (G b).d => A.z ())
    (joint_point D X seed G hg b ω)
  change (jointOrigin D X seed G hg b).z ω = _ at hh
  rw [hh]
  let L := (X ω).block (G b).h.val ((G b).src (X ω))
  have hl : L.hi ≤ n := (X ω).block_hi _ _
  have ht := (L.mark_bounds (2^(m-(G b).d.val/2)) (i+1)).2
  exact ⟨⟨L.mark (2^(m-(G b).d.val/2)) (i+1),by omega⟩,rfl⟩

theorem slice_positive [Fintype Ω] {p : Ω → ℝ} (hp : Positive p (sliceEntries D X seed G hg)) :
    Positive p (Origin.rawProduct (jointOrigin D X seed G hg)) := by
  let A := jointOrigin D X seed G hg
  intro e
  by_cases hn : ∃ ω, Origin.rawProduct A ω e ≠ 0
  · obtain ⟨ω,hω⟩ := hn
    have hs (b : B) : (A b).rawRecord ω (e b) ≠ 0 :=
      fun h => hω (prod_eq_zero (mem_univ b) h)
    choose c hc using fun b => Origin.restore_raw_nonzero (A b) ω _
      (indices D X seed G hg b ω) (e b) (hs b)
    rw [← funext hc]
    exact hp c
  push Not at hn
  change 0 ≤ ∑ ω, p ω * Origin.rawProduct A ω e
  simp [hn]

theorem slice_observable [Fintype Ω] (q : B → Policy)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (he : ∀ i j, (∀ b,
      ((G b).actual D M X i seed).vector (q b) () =
      ((G b).actual D M X j seed).vector (q b) ()) → f i = f j) :
    Observable (sliceEntries D X seed G hg) f := by
  let A := jointOrigin D X seed G hg
  have hh (ω : Ω) (b : B) : (A b).vector (q b) ω =
      ((G b).actual D M X ω seed).vector (q b) () :=
    Origin.vector_eq (ω' := ()) (show (A b).point ω =
      ((G b).actual D M X ω seed).point () from joint_point D X seed G hg b ω) (q b)
  intro p hp
  apply Origin.joint_test A q f hf _ p (slice_positive D X seed G hg hp)
  exact fun i j h => he i j (fun b => (hh i b).symm.trans ((h b).trans (hh j b)))

end
end IntervalSums.TurnRead.Physical.Direct
