/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAssembly
public import IntervalSums.CatalogueTurns
public import IntervalSums.TurnReadLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Role assignments on the exact shifted turn grammar

The two inputs to the plan are the interval contexts and the terminal
score. The chosen shifted trees fix the letters and the rank of every
cut. The resulting plan uses the same sampler for both anchors.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Flow.System Signed Signed.ShiftRows
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P r e k : ℕ} {S A I D J B U T : Type}
    [Fintype I] [Fintype S] [Fintype A] [Fintype U] [Fintype T]
    [DecidableEq U] [DecidableEq T]
    {X : Instance n A S I D} {ε : ℝ} {V : Scale.Reduction n (Scale.scales X) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {G : System U T}
    {L : Layout n m P r e (AcceptedWord X × Fin (2^V.H)) J}
    {p : Projection G (TurnRead.base X V k)}
    (d : Layout.Contexts L p (TurnRead.pick X V k hε hε') B)

def turnPlan (x₀ : Word n A) (score : T → ℝ) : Plan X L :=
  fromEdges p x₀ d.edges (fun z i => by
    rw [← Decorated.total_indicator]
    exact (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.2.1 i) score

theorem anchor {ρ : U → ℝ} (s : AcceptedWord X → ℝ) (hs : ∑ ω, s ω = 1)
    (F : G.Feasible ρ (signedTuples s d.edges.mixed))
    (t : Fin (n+1)) {K h : ℕ} (hk : K ≤ k) (hh : h ≤ V.H+1) :
    ShiftInequalities (spread (weights V.H) s)
      (center (fun ω => (Scale.ranks X V ω.val).r t)) V.H h K ∧
    ShiftInequalities F.law.weight
      (fun i => TurnRead.rank ((F.law.draw i).map p.tuple) t) V.H h K := by
  refine d.edges.shifts (TurnRead.carries k) s hs F t
    (fun ω => (Scale.ranks X V ω.val).r t) ?_ hk hh
  intro z
  exact (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.2.2 t

end
end IntervalSums.Upper.NamedKey.Program
