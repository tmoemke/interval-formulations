/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleProduct
public import IntervalSums.CatalogueEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared edge laws from the individual active computations

Fix a truthful word, shift and common seed. One role may produce
several lists with arbitrary dependence, such as a parent list and
two child lists. Different roles draw independently. On a given port,
each retained role comes from a distinct local role. An edge state may
also contain fixed information through the encoding function.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 2048

structure Roles (T : Type) where
  I : Type
  finite : Fintype I
  eq : DecidableEq I
  X : I → Type
  values : ∀ i, Fintype (X i)
  draw : ∀ i, Law (X i)
  normal : ∀ i, (draw i).Normal
  encode : (∀ i, X i) → T

attribute [local instance] Roles.finite Roles.eq Roles.values

namespace Roles
variable {S T U V : Type} (R : Roles T) (E : Roles S) (get : T → Option S)

def law := (Law.together R.draw).map R.encode

theorem unit : R.law.Normal := Law.together_normal R.draw R.normal

structure Restriction where
  role : E.I ↪ R.I
  read : ∀ j, R.X (role j) → E.X j
  marginal : ∀ j (f : E.X j → ℝ),
    (R.draw (role j)).avg (fun z => f (read j z)) = (E.draw j).avg f
  keeps : (Law.together R.draw).Supports (fun z =>
    get (R.encode z) = some (E.encode (fun j => read j (z (role j)))))

variable {R E get}

theorem Restriction.joint (h : Restriction R E get) (g : S → ℝ) :
    R.law.avg (fun t => (get t).elim 0 g) = E.law.avg g := by
  rw [law,Law.map_avg]
  refine Eq.trans (Law.avg_congr _ (g := fun z =>
    g (E.encode (fun j => h.read j (z (h.role j))))) ?_) ?_
  · intro j hj
    rw [h.keeps j hj]
    rfl
  exact Law.together_restrict R.draw E.draw h.role h.read R.normal h.marginal (g ∘ E.encode)

variable {H : System S T} {G : System U V}
    (p : Projection H G) (v : V) (edge : U → Roles S)

structure AtTuple where
  all : Roles T
  projects : all.law.Supports (fun t => p.tuple t = v)
  uses : ∀ (i : Port) u, G.port v i = some u →
    Restriction all (edge u) (fun t => H.port t i)

namespace AtTuple

variable {p v edge} (a : AtTuple p v edge)

theorem port (i : Port) (g : S → ℝ) :
    a.all.law.avg (fun t => (H.port t i).elim 0 g) =
      (G.port v i).elim 0 (fun u => (edge u).law.avg g) := by
  cases h : G.port v i with
  | some u => exact (a.uses i u h).joint g
  | none =>
    refine Eq.trans (Law.avg_congr _ (g := fun _ => 0) ?_) (a.all.law.avg_const a.all.unit _)
    intro j hj
    have hh := h
    rw [← a.projects j hj] at hh
    cases i <;> simp only [System.port,p.kids] at hh ⊢
    · contradiction
    all_goals
      cases he : H.kids (a.all.law.draw j) <;> simp [he,Branch.map] at hh ⊢

theorem incoming (g : S → ℝ) :
    a.all.law.avg (g ∘ H.src) = (edge (G.src v)).law.avg g :=
  a.port .source g

private theorem add_ports {M N : Type} (K : System M N) (t : N) (g : M → ℝ) :
    (K.kids t).sum g = (K.port t .left).elim 0 g + (K.port t .right).elim 0 g := by
  cases h : K.kids t <;> simp [System.port,h,Branch.sum]

theorem outgoing (g : S → ℝ) :
    a.all.law.avg (fun t => (H.kids t).sum g) =
      (G.kids v).sum (fun u => (edge u).law.avg g) := by
  simp_rw [add_ports]
  rw [Law.avg_add,a.port,a.port]

end AtTuple
end Roles
end
end IntervalSums.Upper.NamedKey.Layout
