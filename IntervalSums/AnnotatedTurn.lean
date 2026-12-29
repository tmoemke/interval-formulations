/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The shifted grammar plan with common observations

The uniform seed and the deterministic state observation are attached
at all ports of a tuple. The underlying experiments, edges and physical
layout still use the same local tests and joint draws.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.CatalogueData
open Classical Flow Flow.System PatternRoles Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

private theorem assignment_witness {n m P r e : ℕ} {Ω J S T U V B : Type}
    {L : Layout n m P r e Ω J} {H : System S T} {G : System U V}
    [Fintype V] [DecidableEq V] [DecidableEq T]
    {p : Projection H G} {x : Ω → Flow.Tree V} {D : V → L.Choices T}
    (a : Assignment p x D B) (ω : Ω) (t : T) (ht : Choices.mass D ω t ≠ 0) :
    ∃ (hv : 0 < (x ω).count (p.tuple t)) (b : B)
      (j : (a.localDraw ω (p.tuple t) hv b).all.law.Ω),
      0 < (a.localDraw ω (p.tuple t) hv b).all.law.weight j ∧
      (a.localDraw ω (p.tuple t) hv b).all.law.draw j = t := by
  by_contra hn
  apply ht
  rw [Choices.test_mass]
  refine Finset.sum_eq_zero fun v _ => ?_
  refine (a.local_test ω v _ (fun _ => 0) ?_).trans (by rw [a.seed.avg_const a.normal,mul_zero])
  intro hv b
  let R := (a.localDraw ω v hv b).all
  refine (R.law.avg_congr (g := fun _ => 0) ?_).trans (R.law.avg_const R.unit 0)
  intro j hj
  apply if_neg
  intro he
  have hp : p.tuple (R.law.draw j) = v := (a.localDraw ω v hv b).projects j hj
  rw [he] at hp
  subst v
  exact hn ⟨hv,b,j,hj,he⟩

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

def notedAssignment :=
  d.assemble trees (d.annotated trees G₀ run) view_eq (Law.uniform (PhysicalSeeds m P))
    (Ports.erase G₀ (N₀ × D) M)
    (fun z => (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1)
    (fun z v hv => (Ordinary.once (TurnRead.eraseProjection (TurnRead.rules k)) v
      (show (TurnRead.base X V k).Accepted (TurnRead.pick X V k hε hε' z) from
        (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1)).resolve_left hv.ne')
    (Law.uniform_normal _)
    (fun ω b => Roles.annotate (E.state (edge ω b) (hn ω b)) (d.stateNote trees G₀ ω b))
    (fun z _ _ _ => (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.1.1)
    (fun ω v hv b => d.annotateAt trees G₀ run _ ω b v hv (real ω v hv b))

def notedPlan (x₀ : Word n A) (score : Ports.Tuple T₀ (N₀ × D) M → ℝ) :
    Program.Plan X (d.layout (TurnRead.pick X V k hε hε')) :=
  Program.fromEdges (Ports.erase G₀ (N₀ × D) M) x₀
    (d.notedAssignment hε hε' run view_eq E edge hn real).edges (fun z i => by
      rw [← Decorated.total_indicator]
      exact (TurnRead.exact X V k hε hε' z.1.property z.2).choose_spec.2.1 i) score

local notation "A₀" => d.notedAssignment hε hε' run view_eq E edge hn real
local notation "U₀" => Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))
local notation "Ω₀" => AcceptedWord X × Fin (2^V.H)

/-- The annotated plan's expectation is a sum of the original local
experiments with the port notes inserted before evaluating the score. -/
theorem noted_total (x₀ : Word n A) (score f : Ports.Tuple T₀ (N₀ × D) M → ℝ) (ω : Ω₀) :
    ((d.notedPlan hε hε' run view_eq E edge hn real x₀ score).law ω).avg (Tree.total f) =
      ∑ v, (Law.uniform (PhysicalSeeds m P)).avg fun b =>
        (d.annotated trees G₀ run v b (d.pick ω v b)).choices.test ω f := by
  refine ((A₀).edges.occurrence ω f).trans ?_
  exact Finset.sum_congr rfl fun v _ =>
    d.test trees (d.annotated trees G₀ run) view_eq (Law.uniform (PhysicalSeeds m P)) ω v f

/-- A nonzero tuple term in the plan has an occupied ordinary occurrence
and a positive local draw. Its seed and draw can be used in `noted_port`. -/
theorem noted_witness (x₀ : Word n A) (score : Ports.Tuple T₀ (N₀ × D) M → ℝ)
    (ω : Ω₀) (t : Ports.Tuple T₀ (N₀ × D) M)
    (ht : ((d.notedPlan hε hε' run view_eq E edge hn real x₀ score).terms t).value ω ≠ 0) :
    ∃ (hv : 0 < (trees ω).count t.1) (b : PhysicalSeeds m P)
      (j : ((A₀).localDraw ω t.1 hv b).all.law.Ω),
      0 < ((A₀).localDraw ω t.1 hv b).all.law.weight j ∧
      ((A₀).localDraw ω t.1 hv b).all.law.draw j = t :=
  assignment_witness (A₀) ω t ht

omit [Fintype S] [Fintype A] [Fintype D] [Fintype M]
/-- Annotation changes only the deterministic encoding of a local draw. -/
theorem noted_draw (ω : Ω₀) (v : T₀) (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m P)
    (j : ((A₀).localDraw ω v hv b).all.law.Ω) :
    ((A₀).localDraw ω v hv b).all.law.draw j =
      Ports.annotate (d.portNote trees G₀ v b (d.pick ω v b))
        ((real ω v hv b).localDraw.all.law.draw j) := rfl

private theorem note_at_port {U T N : Type} (G : System U T) (τ : Port → N)
    (t : Ports.Tuple T D M) {i : Port} {u : U} {a : N} {q : D}
    (h : (Ports.system G (N × D) M).port (Ports.annotate τ t) i = some (u,a,q)) :
    G.port t.1 i = some u ∧ τ i = a ∧
      (Ports.system G D M).port t i = some (u,q) := by
  rw [Ports.port_annotate] at h
  rcases t with ⟨v,x,y,z,c⟩
  let tag : Port → D := fun j => match j with
    | .source => x
    | .left => y
    | .right => z
  have hp := Ports.at_port G v tag c i
  change (Ports.system G D M).port (v,x,y,z,c) i = _ at hp
  rw [hp] at h
  cases hs : G.port v i with
  | none => rw [hs] at h; contradiction
  | some r =>
    rw [hs] at h
    cases h
    exact ⟨rfl,rfl,by rw [hp,hs]; rfl⟩

/-- Each occupied enlarged port determines its ordinary state,
the common observation there and the original list data. -/
theorem noted_port (ω : Ω₀) (v : T₀) (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m P)
    (j : ((A₀).localDraw ω v hv b).all.law.Ω)
    (hj : 0 < ((A₀).localDraw ω v hv b).all.law.weight j)
    {i : Port} {u : U₀} {a : N₀} {q : D}
    (h : (Ports.system G₀ (N₀ × D) M).port
      (((A₀).localDraw ω v hv b).all.law.draw j) i = some (u,a,q)) :
    (G₀).port v i = some u ∧ d.stateNote trees G₀ ω b u = a ∧
      (Ports.system G₀ D M).port ((real ω v hv b).localDraw.all.law.draw j) i = some (u,q) := by
  rw [noted_draw] at h
  obtain ⟨hs,ha,hr⟩ := note_at_port _ _ _ h
  have hh : ((real ω v hv b).localDraw.all.law.draw j).1 = v := (real ω v hv b).projects j hj
  rw [hh] at hs
  exact ⟨hs,(d.portNote_at trees G₀ hv b i u hs).symm.trans ha,hr⟩

/-- Two local draws at the same enlarged state have a shared seed
and identical observation tokens. Their samples may differ. -/
theorem noted_joined {ω ω' : Ω₀} {v v' : T₀}
    (hv : 0 < (trees ω).count v) (hv' : 0 < (trees ω').count v')
    {b b' : PhysicalSeeds m P}
    (j : ((A₀).localDraw ω v hv b).all.law.Ω)
    (j' : ((A₀).localDraw ω' v' hv' b').all.law.Ω)
    (hj : 0 < ((A₀).localDraw ω v hv b).all.law.weight j)
    (hj' : 0 < ((A₀).localDraw ω' v' hv' b').all.law.weight j')
    {i i' : Port} {u : U₀} {a : N₀} {q : D}
    (h : (Ports.system G₀ (N₀ × D) M).port
      (((A₀).localDraw ω v hv b).all.law.draw j) i = some (u,a,q))
    (h' : (Ports.system G₀ (N₀ × D) M).port
      (((A₀).localDraw ω' v' hv' b').all.law.draw j') i' = some (u,a,q)) :
    b = b' ∧ (d.observations trees G₀ b).token u ω = (d.observations trees G₀ b).token u ω' := by
  have ha := (d.noted_port hε hε' run view_eq E edge hn real ω v hv b j hj h).2.1
  have ha' := (d.noted_port hε hε' run view_eq E edge hn real ω' v' hv' b' j' hj' h').2.1
  have he := ha.trans ha'.symm
  have hb : b = b' := congrArg Prod.fst he
  subst b'
  exact ⟨rfl,congrArg Prod.snd he⟩

end
end IntervalSums.Upper.NamedKey.GridFit.CatalogueData
