/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleContext

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembly by context selection

At a fixed shifted word and seed, each occupied tuple picks a context.
We check the mass of that context and vanishing of the others. The
tests used to prove balance and the count of every enlarged tuple
then follow without postulating equality of joint distributions.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J S T U V B : Type} (L : Layout n m P r e Ω J)
    {H : System S T} {G : System U V} [DecidableEq V]
    (p : Projection H G) (x : Ω → Flow.Tree V)

structure Contexts (B : Type) where
  valid : ∀ ω, G.Accepted (x ω)
  seed : Law B
  normal : seed.Normal
  edge : Ω → B → U → Roles S
  root : ∀ ω b, (edge ω b (G.src (x ω).top)).law.Supports H.root
  K : V → Type
  finite : ∀ v, Fintype (K v)
  run : ∀ v, B → K v → L.Experiment T
  absent : ∀ ω v, (x ω).count v = 0 → ∀ b j, (run v b j).view.mass ω = 0
  pick : ∀ ω v, 0 < (x ω).count v → B → K v
  mass : ∀ ω v (hv : 0 < (x ω).count v) b j,
    (run v b j).view.mass ω = if j = pick ω v hv b then (x ω).count v else 0
  actual : ∀ ω v (hv : 0 < (x ω).count v) b,
    (run v b (pick ω v hv b)).Realization p ω v (edge ω b)

attribute [local instance] Contexts.finite

namespace Contexts
variable {L p x} (d : Contexts L p x B)

def choices (v : V) :=
  Choices.average d.seed (fun b => Choices.merge (fun j => (d.run v b j).choices))

theorem absent_test (ω : Ω) (v : V) (hz : (x ω).count v = 0) (f : T → ℝ) :
    (d.choices v).test ω f = 0 := by
  rw [choices,Choices.average_test]
  refine Eq.trans (Law.avg_congr _ (g := fun _ => 0) ?_) (d.seed.avg_const d.normal _)
  intro j _
  rw [Choices.merge_test]
  exact sum_eq_zero fun i _ => Experiment.absent _ ω (d.absent ω v hz _ i) _

theorem occupied_test (ω : Ω) (v : V) (hv : 0 < (x ω).count v) (f : T → ℝ) :
    (d.choices v).test ω f = (x ω).count v *
      d.seed.avg (fun b => (d.actual ω v hv b).localDraw.all.law.avg f) := by
  rw [choices,Choices.average_test,← Law.avg_scale]
  apply Law.avg_congr
  intro r _
  let b := d.seed.draw r
  rw [Choices.merge_test,sum_eq_single_of_mem (d.pick ω v hv b) (mem_univ _)]
  · refine ((d.actual ω v hv b).test f).trans ?_
    rw [d.mass ω v hv,if_pos rfl]
  intro j _ hj
  apply Experiment.absent
  rw [d.mass ω v hv,if_neg hj]

def assignment : Assignment p x d.choices B where
  valid := d.valid
  seed := d.seed
  normal := d.normal
  edge := d.edge
  root := d.root
  localDraw ω v h b := (d.actual ω v h b).localDraw
  absent := d.absent_test
  occupied := d.occupied_test

def edges : Edges p x d.choices := d.assignment.edges

theorem counts [Fintype Ω] [Fintype V] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (ω : Ω) (t : T) :
    (d.edges.feasible ω).law.avg (fun y => y.count t) =
      (Choices.terms d.choices t).value ω :=
  d.edges.counts ω t

end Contexts
end
end IntervalSums.Upper.NamedKey.Layout
