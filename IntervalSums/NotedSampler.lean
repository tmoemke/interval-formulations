/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnnotatedTurn
public import IntervalSums.RolePlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Anchor estimates and local witnesses for the signed sampler

The annotated plan uses the same law averaged over shifts as the
edge construction. A positive occurrence in a sampled tree forces a
nonzero signed marginal. Some shifted word therefore supplies a positive
local draw of that tuple, even if other contributions cancel.
-/
namespace IntervalSums.Upper.NamedKey.Program.Plan
open Classical Finset Flow Flow.System Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

variable {n m P r e H : ℕ} {S A I Z J : Type} [Fintype A]
    {X : Instance n A S I Z}
    {B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J} (L : Plan X B)
    (a : AcceptedWord X → Z → ℕ) (g : Z → ℕ)
    (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1) (hp : Positive s (records X B a g))

local notation "F₀" => sampler X _ (L.sample X B a g) L.separated s ht hp

theorem sampler_term (i : (F₀).law.Ω) (hi : 0 < (F₀).law.weight i) (t : L.T)
    (hc : 0 < ((F₀).law.draw i).count t) :
    ∃ ω, (L.terms t).value ω ≠ 0 := by
  let F := F₀
  have he : 0 < F.law.avg (fun x => x.count t) :=
    (mul_pos hi hc).trans_le (single_le_sum
      (f := fun j => F.law.weight j * (F.law.draw j).count t)
      (fun j _ => mul_nonneg (F.law.nonneg j)
        ((F.law.draw j).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))) (mem_univ i))
  rw [F.realizes.tuple_mass] at he
  by_contra! hz
  exact he.ne' (by simp only [signedTuples,jointLaw,Law.mix_avg,L.counts,hz,mul_zero,sum_const_zero])

end
end IntervalSums.Upper.NamedKey.Program.Plan

namespace IntervalSums.Upper.NamedKey.GridFit.CatalogueData
open Classical Flow Flow.System PatternRoles Layout Signed Signed.ShiftRows
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values
attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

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

local notation "trees" => TurnRead.pick X V k hε hε'
local notation "G₀" => TurnRead.base X V k
local notation "N₀" => Note m P (AcceptedWord X × Fin (2^V.H))
local notation "T₀" => TurnRead.Choice X V k

local notation "A₀" => d.notedAssignment hε hε' run view_eq E edge hn real
local notation "B₀" => d.layout (TurnRead.pick X V k hε hε')

variable (x₀ : Word n A) (score : Ports.Tuple (TurnRead.Choice X V k)
      (Note m P (AcceptedWord X × Fin (2^V.H)) × D) M → ℝ)
    (a : AcceptedWord X → Z → ℕ) (g : Z → ℕ)
    (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1)
    (hp : Positive s (Program.records X (d.layout (TurnRead.pick X V k hε hε')) a g))

local notation "L₀" => d.notedPlan hε hε' run view_eq E edge hn real x₀ score
local notation "F₀" => sampler X _ (Program.Plan.sample X (B₀) a g (L₀)) (Program.Plan.separated (L₀)) s ht hp

theorem noted_anchor (t : Fin (n+1)) {K h : ℕ} (hk : K ≤ k) (hh : h ≤ V.H+1) :
    ShiftInequalities (spread (weights V.H) s)
      (center (fun ω => (Scale.ranks X V ω.val).r t)) V.H h K ∧
    ShiftInequalities (F₀).law.weight
      (fun i => TurnRead.rank (((F₀).law.draw i).map
        (Ports.erase G₀ (N₀ × D) M).tuple) t) V.H h K := by
  refine (A₀).edges.shifts (TurnRead.carries k) s ht (F₀) t
    (fun ω => (Scale.ranks X V ω.val).r t) ?_ hk hh
  intro z
  exact (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.2.2 t

theorem noted_sample_witness (i : (F₀).law.Ω) (hi : 0 < (F₀).law.weight i)
    (t : Ports.Tuple T₀ (N₀ × D) M) (hc : 0 < ((F₀).law.draw i).count t) :
    ∃ (ω : AcceptedWord X × Fin (2^V.H)) (hv : 0 < (trees ω).count t.1)
      (b : PhysicalSeeds m P) (j : ((A₀).localDraw ω t.1 hv b).all.law.Ω),
      0 < ((A₀).localDraw ω t.1 hv b).all.law.weight j ∧
      ((A₀).localDraw ω t.1 hv b).all.law.draw j = t := by
  obtain ⟨ω,hω⟩ := (L₀).sampler_term a g s ht hp i hi t hc
  exact ⟨ω,d.noted_witness hε hε' run view_eq E edge hn real x₀ score ω t hω⟩

end
end IntervalSums.Upper.NamedKey.GridFit.CatalogueData
