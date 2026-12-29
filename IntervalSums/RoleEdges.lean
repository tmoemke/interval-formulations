/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RolePorts
public import IntervalSums.CataloguePlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Putting simultaneous role restrictions into the interval plan

First fix the common randomness, then take the product across the
computations at one tuple. Only the local tests of occupied tuples
need to be identified with these draws. This also handles empty
sources and ordinary tuples without a truthful occurrence.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J S T U V B : Type} {A : Layout n m P r e Ω J}
    {H : System S T} {G : System U V} [DecidableEq V]
    (p : Projection H G) (x : Ω → Flow.Tree V) (D : V → A.Choices T)

structure Assignment (B : Type) where
  valid : ∀ ω, G.Accepted (x ω)
  seed : Law B
  normal : seed.Normal
  edge : Ω → B → U → Roles S
  root : ∀ ω b, (edge ω b (G.src (x ω).top)).law.Supports H.root
  localDraw : ∀ ω v, 0 < (x ω).count v → ∀ b, Roles.AtTuple p v (edge ω b)
  absent : ∀ ω v, (x ω).count v = 0 → ∀ f, (D v).test ω f = 0
  occupied : ∀ ω v (hv : 0 < (x ω).count v) f, (D v).test ω f =
    (x ω).count v * seed.avg (fun b => (localDraw ω v hv b).all.law.avg f)

namespace Assignment
variable {p x D} (a : Assignment p x D B)

def state (ω : Ω) (u : U) := a.seed.bind (fun b => (a.edge ω b u).law)

theorem local_test (ω : Ω) (v : V) (f : T → ℝ) (g : B → ℝ)
    (he : ∀ hv b, (a.localDraw ω v hv b).all.law.avg f = g b) :
    (D v).test ω f = (x ω).count v * a.seed.avg g := by
  have hn : 0 ≤ (x ω).count v := (x ω).total_nonneg
    (fun _ => ite_nonneg zero_le_one le_rfl)
  rcases hn.eq_or_lt with hz|hp
  · rw [a.absent ω v hz.symm,← hz,zero_mul]
  rw [a.occupied ω v hp]
  simp_rw [he]

private theorem children (ω : Ω) (k : Branch U) (g : S → ℝ) :
    a.seed.avg (fun b => k.sum (fun u => (a.edge ω b u).law.avg g)) =
      k.sum (fun u => (a.state ω u).avg g) := by
  cases k <;> simp only [Branch.sum,state,Law.bind_avg,Law.avg_add,Law.avg_const _ a.normal]

def edges : Edges p x D where
  valid := a.valid
  edge := a.state
  normal _ := Law.bind_normal a.normal (fun _ => Roles.unit _)
  root ω := Law.mix_support _ a.seed.nonneg _ (fun j _ => a.root ω (a.seed.draw j))
  forget ω v g := by
    refine (a.local_test ω v (g ∘ p.tuple) (fun _ => g v) ?_).trans
      (by rw [Law.avg_const _ a.normal])
    intro hv b
    let r := a.localDraw ω v hv b
    exact (r.all.law.avg_congr (g := fun _ => g v)
      (fun j hj => congrArg g (r.projects j hj))).trans (r.all.law.avg_const r.all.unit _)
  incoming ω v g := by
    rw [state,Law.bind_avg]
    exact a.local_test ω v _ _ (fun hv b => (a.localDraw ω v hv b).incoming g)
  outgoing ω v g := by
    rw [← a.children]
    exact a.local_test ω v _ _ (fun hv b => (a.localDraw ω v hv b).outgoing g)

end Assignment
end
end IntervalSums.Upper.NamedKey.Layout
