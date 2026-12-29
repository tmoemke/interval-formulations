/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProbeStart
public import IntervalSums.SignedLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Permutation invariance of a discarded source list

At a fixed sample the marked list is a product. Its one-slot law may vary
across samples. Permuting the slots leaves every local test unchanged,
so this identity survives summation over the installed plan.
-/
namespace IntervalSums.Flow.Sample

/-- This also allows the array to be split into copied and fresh slots. -/
theorem Exchangeable.reindex {A X I J : Type} {L : Law A} {z : A → J → X}
    (h : Exchangeable L z) (e : I ↪ J) : Exchangeable L (fun a => z a ∘ e) := by
  classical
  intro σ f
  let q := Equiv.ofInjective e e.injective
  let τ := σ.extendDomain q
  have he (i : I) : τ (e i) = e (σ i) := Equiv.Perm.extendDomain_apply_image σ q i
  simpa only [Function.comp_def,he] using h τ (fun z => f (z ∘ e))

/-- The gap between the chosen mean and the full mean is an admissible
discard observation. The continuation can inspect the whole outcome. -/
theorem Exchangeable.observe_discard {A X G I J B C : Type} {L : Law A} {z : A → J → X}
    (h : Exchangeable L z) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype G] [Nonempty G]
    [Nonempty (I ↪ B)] [Nonempty (I ↪ C)] {F : G → X → ℝ} {R W : ℝ}
    (e : (B ⊕ C) ≃ J) (hR : Complexity F I R) (hW : 0 ≤ W) (choose : A → G) :
    Observation L (fun a => W * ((Law.uniform B).avg
      (fun b => F (choose a) (z a (e (.inl b)))) -
        (Law.uniform J).avg (fun j => F (choose a) (z a j))))
      (2 * W * (1 - (Fintype.card B : ℝ) / Fintype.card J) * R) := by
  rw [← Fintype.card_congr e]
  refine Observation.discard hR hW _ (h.reindex e.toEmbedding) choose ?_
  intro i _
  let a := L.draw i
  have ht (f : J → ℝ) : (Law.uniform (B ⊕ C)).avg (fun j => f (e j)) =
      (Law.uniform J).avg f := by
    rw [Law.uniform_avg,Law.uniform_avg,Fintype.card_congr e,Equiv.sum_comp e f]
  exact congrArg (fun y => W * ((Law.uniform B).avg
    (fun b => F (choose a) (z a (e (.inl b)))) - y))
      (ht (fun j => F (choose a) (z a j))).symm

end IntervalSums.Flow.Sample

namespace IntervalSums.Upper.NamedKey.Layout

def Choices.Symmetric {n m P r e : ℕ} {Ω J T Y I A : Type} {L : Layout n m P r e Ω J}
    [DecidableEq Y] (d : L.Choices T) (key : T → Y) (b : Y) (read : T → I → A) :=
  ∀ ω (σ : Equiv.Perm I) (f : (I → A) → ℝ),
    d.test ω (fun t => if key t = b then f (read t ∘ σ) else 0) =
      d.test ω (fun t => if key t = b then f (read t) else 0)

end IntervalSums.Upper.NamedKey.Layout

namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M B : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} {p : Parallel s roles c k h}

namespace Routing
variable {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)
    (other : ∀ b i, p.All → s.At b i) (probe : Probe p other M) (τ : Port → B)

local notation "observed" => Experiment.annotate (d.sample blank μ v hμ hv other probe) τ
local notation "reported" => reportTuple d blank other probe τ

variable {Y : Type} [DecidableEq Y] (key : Ports.Tuple V (B × D) M → Y) (b : Y)

theorem sample_perm (a : R) (read : Ports.Tuple V (B × D) M → p.Ordered a)
    (hk : ∀ z y r, key (reported z y r) = b)
    (hr : ∀ z y r, read (reported z y r) = (y a).source ∘ (p.order a).symm) :
    (observed).choices.Symmetric key b read := by
  intro ω σ f
  rw [sample_test,sample_test]
  simp only [hk,hr,if_true]
  apply congrArg (s.mass ω * ·)
  exact (p.ordered_avg μ v hμ hv ω a (fun z => f (z ∘ σ))).trans
    ((Law.iid_perm _ σ f).trans (p.ordered_avg μ v hμ hv ω a f).symm)

theorem sample_perm_miss {I A : Type} (read : Ports.Tuple V (B × D) M → I → A)
    (hm : ∀ z y r, key (reported z y r) ≠ b) :
    (observed).choices.Symmetric key b read := by
  intro ω σ f
  rw [sample_test,sample_test]
  simp only [hm,if_false]

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
local notation "trees" => pick P V k hε hε'

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "fullTuple" => Ports.Tuple (Choice P V k) (envAt) D

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw probe

variable [Fintype A] [Fintype S] [Fintype D]
    (x₀ : Word n A) (score : Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z) D → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score

open Signed Flow

theorem listPlan_symmetric {C J Y : Type} [DecidableEq Y] (key : fullTuple → Y)
    (a : Y) (read : fullTuple → J → C)
    (h : ∀ v, Picked P V k hε hε' v → ∀ b j,
      ((cat).annotated trees grammarAt runs v b j).choices.Symmetric key a read) :
    let L := (planAt).jointLaw P ((cat).layout trees)
    ∀ ω (σ : Equiv.Perm J) (f : (J → C) → ℝ),
      localTotal L key a (fun t => f (read t ∘ σ)) ω =
        localTotal L key a (fun t => f (read t)) ω := by
  intro L ω σ f
  simp only [L,localTotal,Program.Plan.jointLaw,Law.mix_avg,
    listPlan_total P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (ShiftRows.weights V.H ω i * ·)
  refine Finset.sum_congr rfl fun v _ => ?_
  apply Law.avg_congr
  intro j _
  let b := (Law.uniform (PhysicalSeeds m M)).draw j
  let c := (cat).pick (ω,i) v b
  by_cases hv : 0 < (trees (ω,i)).count v
  · exact h v ⟨(ω,i),hv⟩ b c (ω,i) σ f
  have hz : ((cat).annotated trees grammarAt runs v b c).view.mass (ω,i) = 0 := by
    change (runs v b c).view.mass (ω,i) = _
    rw [listRun_view,CatalogueData.at_mass,if_neg (fun h => hv h.1)]
  have he := ((cat).annotated trees grammarAt runs v b c).absent (ω,i) hz
  exact (he _).trans (he _).symm

end
end IntervalSums.TurnRead.Physical
