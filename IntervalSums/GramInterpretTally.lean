/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretRanks
public import IntervalSums.PacketTruthfulRank

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport of local fees through the enlarged sampler

For the sampler over a single input, the projected tuple totals force
the entire original tree. Consequently a fee of the projected ranks
which is additive on locally witnessed trees has the prescribed signed
expectation under the new law as well.
-/
namespace IntervalSums.TurnRead.Physical.Build.Enlarged
open Finset Flow Flow.System Signed Signed.Gram Upper.NamedKey

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable section

variable {n k m M r e : ℕ} {S A I Z C U T J : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ} {G : System U T}
    {q : Projection G (base P V k)} {A₀ : Layout n m M r e (Legal (base P V k)) J}
    {D : Choice P V k → A₀.Choices T}
    (E : Layout.Edges q (fun ω : Legal (base P V k) => ω.val) D)

local notation "Ω" => Legal (base P V k)

theorem truthful (ω : Ω) :
    (E.feasible ω).law.Supports (fun x => x.map q.tuple = ω.val) := by
  intro i hi
  let F := E.feasible ω
  refine (q.accepted (F.supports i hi)).eq_of_fixed_choices ω.property
    (TurnRead.separated _) ?_
    (fun _ _ => Ordinary.source_unique (eraseProjection (rules k)) ω.property.2)
  intro v hv
  let f : Choice P V k → ℝ := fun u => if u = v then 1 else 0
  have he : F.law.avg (fun x => (x.map q.tuple).count v) = ω.val.count v := by
    simp only [Flow.Tree.count,Flow.Tree.map_total]
    exact E.project ω f
  rw [← he]
  exact (mul_pos hi hv).trans_le (single_le_sum
    (f := fun j => F.law.weight j * ((F.law.draw j).map q.tuple).count v)
    (fun j _ => mul_nonneg (F.law.nonneg j)
      (((F.law.draw j).map q.tuple).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl)))
    (mem_univ i))

def Witnessed (D : Choice P V k → A₀.Choices T) (x : Flow.Tree T) : Prop :=
  ∀ t, 0 < x.count t → ∃ ω, 0 < Layout.Choices.mass D ω t

theorem truthful_witness (ω : Ω) : (E.feasible ω).law.Supports (Witnessed D) := by
  intro i hi t ht
  let F := E.feasible ω
  refine ⟨ω,?_⟩
  rw [← F.realizes.tuple_mass]
  exact (mul_pos hi ht).trans_le (single_le_sum
    (f := fun j => F.law.weight j * (F.law.draw j).count t)
    (fun j _ => mul_nonneg (F.law.nonneg j)
      ((F.law.draw j).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))) (mem_univ i))

variable (ho : ∀ j, Observable (measurements P V B) (fun ω => A₀.records ω j))
    (hs : Admissible P V m B s)

theorem witnessed : (feasible E ho hs).law.Supports (Witnessed D) := by
  intro i hi t ht
  obtain ⟨ω,_,hw⟩ := witness E ho hs i hi t ht
  exact ⟨ω,hw⟩

theorem tally (g : RankData n V.H → ℝ) (f : T → ℝ)
    (he : ∀ x : Flow.Tree T, G.Accepted x → Witnessed D x →
      x.total f = g (projectedRanks q x)) :
    (feasible E ho hs).law.avg (fun x => g (projectedRanks q x)) =
      eval s (fun ω => g (legalRanks P V ω)) := by
  let F := feasible E ho hs
  rw [F.law.avg_congr (g := Flow.Tree.total f)
    (fun i hi => (he _ (F.supports i hi) (witnessed E ho hs i hi)).symm),
    F.avg_total,signed_total]
  apply congrArg (eval s)
  funext ω
  let L := E.feasible ω
  refine Eq.trans ?_ (L.law.avg_const L.normal _)
  apply L.law.avg_congr
  intro j hj
  rw [he _ (L.supports j hj) (truthful_witness E ω j hj),projectedRanks,
    dif_pos (q.accepted (L.supports j hj))]
  have hω : (⟨_,q.accepted (L.supports j hj)⟩ : Ω) = ω := Subtype.ext (truthful E ω j hj)
  rw [hω]

end
end IntervalSums.TurnRead.Physical.Build.Enlarged
