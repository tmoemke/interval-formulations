/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridJoint
public import IntervalSums.RoleEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A joint address experiment for each local context

The list lengths and address draws are fixed by the context, before
the word is known. A partial constructor reads the simultaneous label
vector. On a truthful occurrence it must return the actual enlarged
tuple on every positive draw.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J S T U V B : Type} {L : Layout n m P r e Ω J}

structure Experiment (L : Layout n m P r e Ω J) (T : Type) where
  view : GridFit.Section L
  I : Type
  finite : Fintype I
  eq : DecidableEq I
  X : I → Type
  values : ∀ i, Fintype (X i)
  draw : ∀ i, Law (X i)
  normal : ∀ i, (draw i).Normal
  raw : ∀ b, (∀ i, X i) → view.Raw b
  inputs : ∀ b j, (∀ i, X i) → view.At b j
  pack : ∀ y, view.Results raw inputs y → Option T

attribute [local instance] Experiment.finite Experiment.eq Experiment.values

namespace Experiment
variable (c : L.Experiment T)

def choices := c.view.joint c.raw c.inputs (Law.together c.draw) c.pack

def roles (f : (∀ i, c.X i) → T) : Roles T :=
  ⟨c.I,c.finite,c.eq,c.X,c.values,c.draw,c.normal,f⟩

theorem absent (ω : Ω) (h : c.view.mass ω = 0) (g : T → ℝ) :
    c.choices.test ω g = 0 := by
  rw [choices,GridFit.Section.joint_test,h,zero_mul]

variable {H : System S T} {G : System U V}
    (p : Projection H G) (ω : Ω) (v : V) (edge : U → Roles S)

structure Realization where
  build : (∀ i, c.X i) → T
  correct : (Law.together c.draw).Supports (fun y =>
    c.pack y (c.view.labels c.raw c.inputs ω y) = some (build y))
  projects : (c.roles build).law.Supports (fun t => p.tuple t = v)
  uses : ∀ (i : Port) u, G.port v i = some u →
    Roles.Restriction (c.roles build) (edge u) (fun t => H.port t i)

namespace Realization
variable {c p ω v edge} (r : c.Realization p ω v edge)

def localDraw : Roles.AtTuple p v edge := ⟨c.roles r.build,r.projects,r.uses⟩

theorem test (g : T → ℝ) :
    c.choices.test ω g = c.view.mass ω * r.localDraw.all.law.avg g := by
  rw [choices,GridFit.Section.joint_test]
  apply congrArg (c.view.mass ω * ·)
  refine Law.avg_congr _ (g := fun y => g (r.build y)) ?_
  intro j hj
  rw [r.correct j hj]
  rfl

end Realization
end Experiment

namespace Choices
variable (seed : Law B) (d : B → L.Choices T)

def average : L.Choices T where
  Y := Σ j : seed.Ω, (d (seed.draw j)).Y
  finite := inferInstance
  coefficient y := seed.weight y.1 * (d (seed.draw y.1)).coefficient y.2
  nonneg y := mul_nonneg (seed.nonneg y.1) ((d (seed.draw y.1)).nonneg y.2)
  batch y := (d (seed.draw y.1)).batch y.2
  make y := (d (seed.draw y.1)).make y.2

theorem average_test (ω : Ω) (g : T → ℝ) :
    (average seed d).test ω g = seed.avg (fun b => (d b).test ω g) := by
  simp only [test,average,Law.avg,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

end Choices
end
end IntervalSums.Upper.NamedKey.Layout
