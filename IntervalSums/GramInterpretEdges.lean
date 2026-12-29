/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretProjection
public import IntervalSums.RoleEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling an enlarged decorated grammar from the main columns

A balanced family of local choices generates a law for each exact
derivation. Observability of the catalogue records allows their signed
combination to yield a nonnegative enlarged flow. All projected tuple
totals and all additive scores use that same flow.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Finset Flow Flow.System Signed Signed.Gram Upper.NamedKey

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

noncomputable section

variable {n k m M r e : ℕ} {S A I Z C U T J : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}


variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ} {G : System U T}
    {q : Projection G (base P V k)} {A₀ : Layout n m M r e (Legal (base P V k)) J}
    {D : (Choice P V k) → A₀.Choices T}
    (E : Layout.Edges q (fun ω : Legal (base P V k) => ω.val) D)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => A₀.records ω j))

namespace Enlarged

local notation "laws" => fun ω => (E.feasible ω).law

include ho in
theorem sample : Sample (measurements P V B) (laws) G := by
  refine ⟨fun ω => (E.feasible ω).normal,fun ω => (E.feasible ω).supports,?_⟩
  intro t
  simp_rw [E.counts]
  exact fun p hp => (Layout.Choices.terms D t).observable p (fun j => ho j p hp)

variable (hs : Admissible P V m B s)
include ho hs

theorem feasible :
    G.Feasible (G.signedRoots s (laws)) (signedTuples s (laws)) :=
  signed_feasible_of_separate s _ (q.rootsSeparate (TurnRead.separated _))
    hs.1 (sample E ho).normal (sample E ho).support ((sample E ho).nonneg hs.2.1)

theorem projective : Projective s q (feasible E ho hs).law := by
  let F := feasible E ho hs
  refine ⟨F.normal,F.supports,fun f => ?_⟩
  rw [F.avg_total,signed_total]
  simp only [E.project]
  rfl

theorem score (f : T → ℝ) :
    (feasible E ho hs).law.avg (Flow.Tree.total f) =
      eval s (fun ω => ∑ v, (D v).test ω f) := by
  rw [Feasible.avg_total,signed_total]
  simp only [E.occurrence]
  rfl

/-- Every positive sampled occurrence has a witness with a positive
original coefficient, even if some of the coefficients are negative. -/
theorem witness (i : (feasible E ho hs).law.Ω) (hi : 0 < (feasible E ho hs).law.weight i)
    (t : T) (ht : 0 < ((feasible E ho hs).law.draw i).count t) :
    ∃ ω, 0 < s ω ∧ 0 < Layout.Choices.mass D ω t := by
  let F := feasible E ho hs
  have pos : 0 < F.law.avg (fun x => x.count t) :=
    (mul_pos hi ht).trans_le (single_le_sum
      (f := fun j => F.law.weight j * (F.law.draw j).count t)
      (fun j _ => mul_nonneg (F.law.nonneg j)
        ((F.law.draw j).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))) (mem_univ i))
  rw [F.realizes.tuple_mass] at pos
  simp only [signedTuples,E.counts] at pos
  by_contra! h
  apply pos.not_ge
  refine sum_nonpos fun ω _ => ?_
  change s ω * Layout.Choices.mass D ω t ≤ 0
  rcases le_or_gt (s ω) 0 with hz|hz
  · exact mul_nonpos_of_nonpos_of_nonneg hz (Layout.Choices.mass_nonneg _ _ _)
  exact mul_nonpos_of_nonneg_of_nonpos hz.le (h ω hz)

variable {Y : Type} (a : Layout.Assignment q (fun ω : Legal (base P V k) => ω.val) D Y)

omit ho hs [Fintype (Legal (base P V k))] [Fintype U] [DecidableEq U] [Fintype T] in
theorem local_witness_of_mass (ω : Legal (base P V k)) (t : T)
    (hpos : 0 < Layout.Choices.mass D ω t) :
    ∃ (hv : 0 < ω.val.count (q.tuple t)) (b : Y)
        (j : (a.localDraw ω (q.tuple t) hv b).all.law.Ω),
        0 < (a.localDraw ω (q.tuple t) hv b).all.law.weight j ∧
        (a.localDraw ω (q.tuple t) hv b).all.law.draw j = t := by
  by_contra hn
  apply hpos.ne'
  rw [Layout.Choices.test_mass]
  refine sum_eq_zero fun v _ => ?_
  refine (a.local_test ω v _ (fun _ => 0) ?_).trans (by rw [a.seed.avg_const a.normal,mul_zero])
  intro hv b
  let R := (a.localDraw ω v hv b).all
  refine (R.law.avg_congr (g := fun _ => 0) ?_).trans (R.law.avg_const R.unit 0)
  intro j hj
  apply if_neg
  intro he
  have hp : q.tuple (R.law.draw j) = v := (a.localDraw ω v hv b).projects j hj
  rw [he] at hp
  subst v
  exact hn ⟨hv,b,j,hj,he⟩

theorem local_witness (i : (feasible a.edges ho hs).law.Ω)
    (hi : 0 < (feasible a.edges ho hs).law.weight i) (t : T)
    (ht : 0 < ((feasible a.edges ho hs).law.draw i).count t) :
    ∃ ω, 0 < s ω ∧ ∃ (hv : 0 < ω.val.count (q.tuple t)) (b : Y)
        (j : (a.localDraw ω (q.tuple t) hv b).all.law.Ω),
        0 < (a.localDraw ω (q.tuple t) hv b).all.law.weight j ∧
        (a.localDraw ω (q.tuple t) hv b).all.law.draw j = t := by
  obtain ⟨ω,hω,hpos⟩ := witness a.edges ho hs i hi t ht
  exact ⟨ω,hω,local_witness_of_mass a ω t hpos⟩

end Enlarged
end
end IntervalSums.TurnRead.Physical.Build
