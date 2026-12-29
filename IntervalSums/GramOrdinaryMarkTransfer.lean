/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksPool
public import IntervalSums.GramPacketSampler
public import IntervalSums.GramInterpretTally

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transferring one-mark observations through signed tuple totals

The input law for a single legal derivation has fixed ranks. A uniform
seed on that law suffices to renew every additive mark observation
after taking the signed combination and sampling the resulting flow.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct Enlarged Comparison.Pivot.Band Anchor.Subdivision.Witness

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option quotPrecheck false

noncomputable section

namespace MarkPool

variable {n H m M : ℕ} {I Ω : Type} [Fintype I] (D : Heights n I H)
    (t : Group H m) (i : Fin (perfect (m-t.2.2.val/2)).size)
    (F : MarkData M t.2.2 → PhysicalSeeds m M → ℝ)

def observe (R : RankData n H) (u : PhysicalSeeds m M) :=
  ∑ G : Site n H m, if group G = t ∧ G.Realized R then
    F ((G.pair M (fun _ : Unit => R) () u).mark D t.1.val t.2.2 i) u else 0

local notation "uniform" => Law.uniform (PhysicalSeeds m M)

theorem observe_avg (K : Law Ω) (R : Ω → RankData n H) (seed : Ω → PhysicalSeeds m M) :
    (pairs K R seed t).avg (fun z => F (z.mark D t.1.val t.2.2 i) z.seed) =
    K.avg (fun x => observe D t i F (R x) (seed x)) := by
  simp only [Law.avg,pairs,Fintype.sum_prod_type,observe,mul_sum,ite_mul,mul_ite,
    zero_mul,mul_zero]
  rfl

theorem observe_renew (R : RankData n H) (u : PhysicalSeeds m M) :
    observe D t i (fun z _ => (uniform).avg (F z)) R u =
    (uniform).avg (observe D t i F R) := by
  unfold observe
  rw [Law.avg_sum (uniform) (fun G : Site n H m => fun v =>
    if group G = t ∧ G.Realized R then
      F ((G.pair M (fun _ : Unit => R) () v).mark D t.1.val t.2.2 i) v else 0)]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : group G = t ∧ G.Realized R
  · simp only [if_pos hg]
    rfl
  simp only [if_neg hg,Law.avg_const _ (Law.uniform_normal _)]

end MarkPool

namespace Closed.PacketPlan

attribute [local instance] states labels eqU eqT

variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)
    (seed : Flow.Tree L.T → PhysicalSeeds m M)

local notation "Ω" => Legal (base P V k)
local notation "D₀" => heights P V μ hμ mode
local notation "R₀" => projectedRanks L.proj
local notation "uniform" => Law.uniform (PhysicalSeeds m M)

def AdditiveMarks : Prop :=
  ∀ (t : MarkPool.Group V.H m) (i : Fin (perfect (m-t.2.2.val/2)).size)
    (F : MarkData M t.2.2 → PhysicalSeeds m M → ℝ),
    ∃ f : L.T → ℝ, ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      x.total f = MarkPool.observe D₀ t i F (R₀ x) (seed x)

variable [Fintype (Legal (base P V k))]

def UniformSeed : Prop :=
  ∀ (ω : Ω) (f : PhysicalSeeds m M → ℝ),
    (L.edges.feasible ω).law.avg (fun x => f (seed x)) = (uniform).avg f

variable {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ}
    (ho : ∀ j, Observable (measurements P V B) (fun ω =>
      ((legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout
        (fun ω : Legal (base P V k) => ω.val)).records ω j))
    (h : Admissible P V m B s) (hu : L.UniformSeed seed) (ha : L.AdditiveMarks seed)

local notation "K₀" => (Enlarged.feasible L.edges ho h).law

include hu ha in
theorem fresh : MarkPool.Fresh K₀ R₀ seed D₀ := by
  intro t i F
  let G := fun z (_ : PhysicalSeeds m M) => (uniform).avg (F z)
  have he (f : MarkData M t.2.2 → PhysicalSeeds m M → ℝ) :
      (K₀).avg (fun x => MarkPool.observe D₀ t i f (R₀ x) (seed x)) =
      eval s (fun ω => (uniform).avg (MarkPool.observe D₀ t i f (legalRanks P V ω))) := by
    obtain ⟨g,hg⟩ := ha t i f
    let A := Enlarged.feasible L.edges ho h
    rw [A.law.avg_congr (g := Flow.Tree.total g)
      (fun j hj => (hg _ (A.supports j hj) (witnessed L.edges ho h j hj)).symm),
      A.avg_total,signed_total]
    apply congrArg (eval s)
    funext ω
    rw [← hu ω]
    refine Law.avg_congr _ fun j hj => ?_
    have hp := L.proj.accepted ((L.edges.feasible ω).supports j hj)
    rw [hg _ ((L.edges.feasible ω).supports j hj) (truthful_witness L.edges ω j hj),
      projectedRanks,dif_pos hp]
    have hω : (⟨_,hp⟩ : Ω) = ω := Subtype.ext (truthful L.edges ω j hj)
    rw [hω]
  refine (MarkPool.observe_avg D₀ t i F K₀ R₀ seed).trans ?_
  refine Eq.trans ?_ (MarkPool.observe_avg D₀ t i G K₀ R₀ seed).symm
  rw [he,he]
  apply congrArg (eval s)
  funext ω
  symm
  refine Eq.trans ?_ ((uniform).avg_const (Law.uniform_normal _)
    ((uniform).avg (MarkPool.observe D₀ t i F (legalRanks P V ω))))
  exact (uniform).avg_congr fun j _ => MarkPool.observe_renew D₀ t i F _ _

end Closed.PacketPlan
end
end IntervalSums.TurnRead.Physical.Build
