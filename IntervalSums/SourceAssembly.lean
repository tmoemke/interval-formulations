/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembly with seed-dependent verification transcripts

There is one summand per short header and transcript. At a fixed seed,
an occupied tuple chooses exactly one summand. All tests are taken in
one layout with the ordinary tuple as its outer index.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.CatalogueData
open Classical Finset Flow Flow.System Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Frame.finite

variable {m P n r e : ℕ} {Ω V S T U : Type}
    (d : CatalogueData n m P r e Ω V) [DecidableEq V] (x : Ω → Flow.Tree V)

abbrev Key (v : V) (b : PhysicalSeeds m P) :=
  Σ h : Headers n m P r, (d.frame v (h,b)).Z

def pick (ω : Ω) (v : V) (b : PhysicalSeeds m P) : d.Key v b :=
  ⟨d.choose ω v,(d.frame v (d.choose ω v,b)).truth ω⟩

def atKey (v : V) (b : PhysicalSeeds m P) (j : d.Key v b) :=
  d.view x v (j.1,b) j.2

theorem at_mass [NeZero e] (ω : Ω) (v : V) (b : PhysicalSeeds m P) (j : d.Key v b) :
    (d.atKey x v b j).mass ω =
      if 0 < (x ω).count v ∧ j = d.pick ω v b then 1 else 0 := by
  obtain ⟨h,z⟩ := j
  rw [atKey,mass]
  apply if_congr _ rfl rfl
  change (0 < (x ω).count v ∧ h = d.choose ω v) ∧ z = _ ↔ _
  by_cases he : h = d.choose ω v
  · subst h
    simp [pick]
  constructor
  · exact fun hz => (he hz.1.2).elim
  exact fun hz => (he (congrArg Sigma.fst hz.2)).elim

variable (run : ∀ v b, d.Key v b → (d.layout x).Experiment T)
    (view_eq : ∀ v b j, (run v b j).view = d.atKey x v b j)
    (seed : Law (PhysicalSeeds m P))

def choices (v : V) :=
  Choices.average seed (fun b => Choices.merge (fun j => (run v b j).choices))

variable [NeZero e]

include view_eq in
theorem test (ω : Ω) (v : V) (f : T → ℝ) :
    (d.choices x run seed v).test ω f =
    seed.avg (fun b => (run v b (d.pick ω v b)).choices.test ω f) := by
  rw [choices,Choices.average_test]
  refine Law.avg_congr _ ?_
  intro i _
  let b := seed.draw i
  rw [Choices.merge_test,sum_eq_single_of_mem (d.pick ω v b) (mem_univ _)]
  intro j _ hj
  apply Experiment.absent
  rw [view_eq,at_mass,if_neg (fun e => hj e.2)]

include view_eq in
theorem absent (ω : Ω) (v : V) (h : (x ω).count v = 0) (f : T → ℝ) :
    (d.choices x run seed v).test ω f = 0 := by
  rw [d.test x run view_eq]
  have hz (b) : (run v b (d.pick ω v b)).choices.test ω f = 0 := by
    apply Experiment.absent
    rw [view_eq,at_mass,h,if_neg (fun e => (lt_irrefl _) e.1)]
  simp [Law.avg,hz]

variable {H : System S T} {G : System U V} (proj : Projection H G)
    (valid : ∀ ω, G.Accepted (x ω))
    (once : ∀ ω v, 0 < (x ω).count v → (x ω).count v = 1)
    (hn : seed.Normal) (edge : Ω → PhysicalSeeds m P → U → Roles S)
    (root : ∀ ω b, (edge ω b (G.src (x ω).top)).law.Supports H.root)
    (real : ∀ ω v, 0 < (x ω).count v → ∀ b,
      (run v b (d.pick ω v b)).Realization proj ω v (edge ω b))

def assemble : Assignment proj x (d.choices x run seed) (PhysicalSeeds m P) where
  valid := valid
  seed := seed
  normal := hn
  edge := edge
  root := root
  localDraw ω v h b := (real ω v h b).localDraw
  absent := d.absent x run view_eq seed
  occupied ω v h f := by
    rw [d.test x run view_eq]
    refine Eq.trans ?_ (Law.avg_scale _ _ _)
    apply Law.avg_congr
    intro i _
    rw [(real ω v h _).test,view_eq,at_mass,if_pos ⟨h,rfl⟩]
    exact congrArg (· * _) (once ω v h).symm


/-- For the selector law one may sum all short headers and transcripts
and average over common seeds before conditioning on an occupied key. -/
theorem fixed [Fintype Ω] [Fintype V] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {Y A : Type} [DecidableEq Y]
    (key : T → Y) (b : Y) (sel : T → A) (μ : Law A)
    (h : ∀ v σ j, (run v σ j).choices.Fixed key b sel μ) :
    let a := d.assemble x run view_eq seed proj valid once hn edge root real
    Signed.FixedLaw (fun ω => (a.edges.feasible ω).law) key b sel μ := by
  let a := d.assemble x run view_eq seed proj valid once hn edge root real
  apply a.edges.fixed
  intro v
  exact Choices.average_fixed key b sel μ seed _
    (fun σ => Choices.merge_fixed key b sel μ _ (h v σ))

end
end IntervalSums.Upper.NamedKey.GridFit.CatalogueData
