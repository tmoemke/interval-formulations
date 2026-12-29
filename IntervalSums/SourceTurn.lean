/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceAssembly
public import IntervalSums.OccurrenceOnce
public import IntervalSums.RolePlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The tuple catalogue on the shifted interval grammar

The index outside the compact records is exactly the ordinary turn
tuple. The uniform seed vector is drawn once. All tuple occurrences,
including the zero-height steps, use the same vector.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.CatalogueData
open Classical Flow Flow.System PatternRoles Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n m P r e k : ℕ} [NeZero e] {S A I Z D M : Type}
    [Fintype I] [Fintype S] [Fintype A] [Fintype D] [Fintype M]
    {X : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales X) ε}
    (d : CatalogueData n m P r e (AcceptedWord X × Fin (2^V.H)) (TurnRead.Choice X V k))
    (hε : 0 < ε) (hε' : ε ≤ 1)

variable (run : ∀ v b, d.Key v b →
      (d.layout (TurnRead.pick X V k hε hε')).Experiment (Ports.Tuple (TurnRead.Choice X V k) D M))
    (view_eq : ∀ v b j, (run v b j).view = d.atKey (TurnRead.pick X V k hε hε') v b j)
    (E : EdgeFormat (Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))) D)
    (edge : AcceptedWord X × Fin (2^V.H) → PhysicalSeeds m P → ∀ u j, Law (E.X u j))
    (hn : ∀ ω b u j, (edge ω b u j).Normal)
    (real : ∀ ω v, 0 < (TurnRead.pick X V k hε hε' ω).count v → ∀ b,
      (run v b (d.pick ω v b)).Realization (Ports.erase (TurnRead.base X V k) D M) ω v
        (E.state (edge ω b) (hn ω b)))

def assignment :=
  d.assemble (TurnRead.pick X V k hε hε') run view_eq (Law.uniform (PhysicalSeeds m P))
    (Ports.erase (TurnRead.base X V k) D M)
    (fun z => (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1)
    (fun z v hv => (Ordinary.once (TurnRead.eraseProjection (TurnRead.rules k)) v
      (show (TurnRead.base X V k).Accepted (TurnRead.pick X V k hε hε' z) from
        (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1)).resolve_left hv.ne')
    (Law.uniform_normal _)
    (fun ω b => E.state (edge ω b) (hn ω b))
    (fun z _ _ _ => (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1.1) real

def plan (x₀ : Word n A) (score : Ports.Tuple (TurnRead.Choice X V k) D M → ℝ) :
    Program.Plan X (d.layout (TurnRead.pick X V k hε hε')) :=
  Program.fromEdges (Ports.erase (TurnRead.base X V k) D M) x₀
    (d.assignment hε hε' run view_eq E edge hn real).edges (fun z i => by
      rw [← Decorated.total_indicator]
      exact (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.2.1 i) score

end
end IntervalSums.Upper.NamedKey.GridFit.CatalogueData
