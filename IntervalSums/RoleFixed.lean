/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesDelete
public import IntervalSums.SignedCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a retained key to the selector law on the tree

The factorization is linear in the local choices, also on a key
of mass zero. It survives the sum over contexts, the average over
seeds and the reconstruction of the genuine tree at each word.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Flow.System
noncomputable section

variable {n m P r e : ℕ} {Ω J S T U V Z B Y A : Type} {L : Layout n m P r e Ω J}
    {H : System S T} {G : System U V} {p : Projection H G} {x : Ω → Flow.Tree V}
    [DecidableEq Y] (key : T → Y) (b : Y) (sel : T → A) (μ : Law A)

def Choices.Fixed (d : L.Choices T) :=
  ∀ ω f, d.test ω (fun t => if key t = b then f (sel t) else 0) =
    μ.avg f * d.test ω (fun t => if key t = b then 1 else 0)

theorem Choices.merge_fixed [Fintype Z] (d : Z → L.Choices T)
    (h : ∀ z, (d z).Fixed key b sel μ) : (Choices.merge d).Fixed key b sel μ := by
  intro ω f
  rw [merge_test,merge_test,mul_sum]
  exact sum_congr rfl fun z _ => h z ω f

theorem Choices.average_fixed (σ : Law B) (d : B → L.Choices T)
    (h : ∀ z, (d z).Fixed key b sel μ) : (Choices.average σ d).Fixed key b sel μ := by
  intro ω f
  rw [average_test,average_test,← Law.avg_scale]
  exact Law.avg_congr _ fun _ _ => h _ ω f

variable [DecidableEq V] [Fintype V] [DecidableEq S] [Fintype S]
    [Fintype T] [DecidableEq T] [Fintype Ω]

theorem Edges.fixed {D : V → L.Choices T} (d : Edges p x D)
    (h : ∀ v, (D v).Fixed key b sel μ) :
    Signed.FixedLaw (fun ω => (d.feasible ω).law) key b sel μ := by
  intro ω f
  rw [Signed.localTotal,Signed.localTotal,Feasible.avg_total,Feasible.avg_total,
    Choices.test_all,Choices.test_all,mul_comm _ (μ.avg f),mul_sum]
  exact sum_congr rfl fun v _ => h v ω f

attribute [local instance] Contexts.finite

theorem Contexts.fixed (d : Contexts L p x B)
    (h : ∀ v σ j, (d.run v σ j).choices.Fixed key b sel μ) :
    Signed.FixedLaw (fun ω => (d.edges.feasible ω).law) key b sel μ := by
  apply d.edges.fixed
  intro v
  exact Choices.average_fixed key b sel μ d.seed _
    (fun σ => Choices.merge_fixed key b sel μ _ (h v σ))

end
end IntervalSums.Upper.NamedKey.Layout

namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

variable [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)

namespace Routing
variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    (privateData : p.All → (∀ j, p.Record j) → M)


include hμ hv in
theorem fixed {Y : Type} [DecidableEq Y] (key : V × D × D → Y) (b : Y) (a : R)
    (read : M → p.Pick a) (hr : ∀ z y, read (privateData z y) = (z a).sel) :
    (d.choices μ v blank other raw privateData hμ hv).Fixed
      (fun t => key (retain t)) b (fun t => read t.2.2.2.2) (p.selectors μ a) := by
  intro ω f
  simpa only [mul_ite,mul_one,mul_zero] using
    d.kept μ v hμ hv blank other raw privateData ω a read hr f
      (fun q => if key q = b then 1 else 0)

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel
