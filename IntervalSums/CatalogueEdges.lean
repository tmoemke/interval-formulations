/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueEvents

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local laws on one exact derivation suffice

Fix the shifted word before doing any sampling. For each ordinary tuple
we have a list of choices of requests and a constructor for the enlarged
tuple. The two endpoints of a state use the same law on its enlargements.
Summing the local identities over the exact tree proves balance, even
when a state or tuple occurs more than once.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J S T U V : Type} {A : Layout n m P r e Ω J}
    {H : System S T} {G : System U V} [DecidableEq V]
    (p : Projection H G) (x : Ω → Flow.Tree V) (D : V → A.Choices T)

structure Edges where
  valid : ∀ ω, G.Accepted (x ω)
  edge : Ω → U → Law S
  normal : ∀ ω, (edge ω (G.src (x ω).top)).Normal
  root : ∀ ω, (edge ω (G.src (x ω).top)).Supports H.root
  forget : ∀ ω v (g : V → ℝ),
    (D v).test ω (g ∘ p.tuple) = (x ω).count v * g v
  incoming : ∀ ω v (g : S → ℝ),
    (D v).test ω (g ∘ H.src) = (x ω).count v * (edge ω (G.src v)).avg g
  outgoing : ∀ ω v (g : S → ℝ),
    (D v).test ω (fun t => (H.kids t).sum g) =
      (x ω).count v * (G.kids v).sum (fun s => (edge ω s).avg g)

namespace Edges

variable {p x D} (d : Edges p x D) [Fintype V] [DecidableEq S] [Fintype S]
    [Fintype T] [DecidableEq T] [Fintype Ω]

def initial (ω : Ω) (s : S) :=
  (d.edge ω (G.src (x ω).top)).avg (fun a => if a = s then 1 else 0)

omit [Fintype Ω] [Fintype T] [DecidableEq T] [Fintype V] in
theorem initial_test (ω : Ω) (g : S → ℝ) :
    ∑ s, d.initial ω s * g s = (d.edge ω (G.src (x ω).top)).avg g := by
  simp only [initial,Law.avg,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul]

theorem feasible (ω : Ω) : H.Feasible (d.initial ω) (Choices.mass D ω) := by
  apply feasible_of_test (Choices.mass_nonneg _ _)
  · intro s
    exact Law.avg_nonneg _ (fun _ _ => ite_nonneg zero_le_one le_rfl)
  · intro s hs
    by_contra hn
    have hz : d.initial ω s = 0 := by
      unfold initial
      refine Eq.trans (Law.avg_congr _ (g := fun _ => 0) ?_) (Law.avg_const _ (d.normal ω) _)
      intro i hi
      exact if_neg fun he : (d.edge ω (G.src (x ω).top)).draw i = s => hn (he ▸ d.root ω i hi)
    exact hs.ne' hz
  · simpa only [mul_one] using (d.initial_test ω (fun _ => 1)).trans (d.normal ω)
  intro g
  rw [Choices.test_all,d.initial_test]
  have hs (v) : (D v).test ω (fun t => g (H.src t) - (H.kids t).sum g) =
      (x ω).count v * ((d.edge ω (G.src v)).avg g -
        (G.kids v).sum (fun s => (d.edge ω s).avg g)) := by
    refine (Choices.test_sub (D v) ω (g ∘ H.src) (fun t => (H.kids t).sum g)).trans ?_
    rw [d.incoming,d.outgoing,mul_sub]
  simp_rw [hs]
  rw [Flow.Tree.reconstruct]
  exact (d.valid ω).2.telescopes (fun s => (d.edge ω s).avg g)

theorem counts (ω : Ω) (t : T) :
    (d.feasible ω).law.avg (fun z => z.count t) = (Choices.terms D t).value ω :=
  (d.feasible ω).realizes.tuple_mass t

theorem project (ω : Ω) (g : V → ℝ) :
    (d.feasible ω).law.avg (Flow.Tree.total (g ∘ p.tuple)) = (x ω).total g := by
  rw [Feasible.avg_total,Choices.test_all]
  simp_rw [d.forget]
  exact (x ω).reconstruct g

theorem occurrence (ω : Ω) (f : T → ℝ) :
    (d.feasible ω).law.avg (Flow.Tree.total f) = ∑ v, (D v).test ω f :=
  (Feasible.avg_total _ _).trans (Choices.test_all D ω f)

end Edges
end
end IntervalSums.Upper.NamedKey.Layout
