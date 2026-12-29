/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOrdinaryExperiment
public import IntervalSums.Propagation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared observations in an arbitrary witnessed tree

Labels in adjacent tuples may come from different legal derivations.
Their matching ports force equality of every common observation.
In particular the seed at any occupied tuple equals the root seed.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "G₀" => base P V k
local notation "N₀" => CatalogueData.Note m M Ω
local notation "U₀" => Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))

namespace PacketExperiment

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "A₀" => assignment book e.run e.view e.format e.edge e.normal e.real

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

def seedAt (t : e.plan.T) : PhysicalSeeds m M :=
  (show Ports.Tuple Tuple (N₀ × D) Y from t).2.1.1.1

def Origin (t : e.plan.T) (ω : Ω) : Prop :=
  ∃ (hv : 0 < ω.val.count (e.plan.proj.tuple t)) (b : PhysicalSeeds m M)
      (j : (e.real ω _ hv b).localDraw.all.law.Ω),
    0 < (e.real ω _ hv b).localDraw.all.law.weight j ∧
    Ports.annotate ((book).portNote trees G₀ (e.plan.proj.tuple t) b
      ((book).pick ω (e.plan.proj.tuple t) b)) ((e.real ω _ hv b).localDraw.all.law.draw j) = t

theorem origin {x : Flow.Tree e.plan.T} (hx : Witnessed e.plan.draws x)
    {t : e.plan.T} (ht : 0 < x.count t) : ∃ ω, e.Origin t ω := by
  obtain ⟨ω,hw⟩ := hx t ht
  exact ⟨ω,local_witness_of_mass A₀ ω t hw⟩

theorem port {t : e.plan.T} {ω : Ω} (ht : e.Origin t ω)
    (i : Port) {u : U₀} (hu : (G₀).port (e.plan.proj.tuple t) i = some u) :
    ∃ d : D, e.plan.system.port t i = some (u,(book).stateNote trees G₀ ω (e.seedAt t) u,d) := by
  obtain ⟨hv,b,j,hj,he⟩ := ht
  have hp := (e.real ω _ hv b).localDraw.projects j hj
  let a := (e.real ω _ hv b).localDraw.all.law.draw j
  have hc : a.1 = e.plan.proj.tuple t := hp
  have he' : (G₀).port a.1 i = some u := hc ▸ hu
  have hs : ∃ d, (Ports.system G₀ D Y).port a i = some (u,d) := by
    have eq : ((Ports.system G₀ D Y).port a i).map Prod.fst = some u := by
      rw [← he']
      cases i <;> simp only [System.port,Ports.system] <;> cases (G₀).kids a.1 <;> rfl
    cases h : (Ports.system G₀ D Y).port a i with
    | none => rw [h] at eq; contradiction
    | some p =>
      rw [h] at eq
      exact ⟨p.2,congrArg some (Prod.ext (Option.some.inj eq) rfl)⟩
  obtain ⟨d,hd⟩ := hs
  refine ⟨d,?_⟩
  have hb : e.seedAt t = b := by rw [← he]; rfl
  rw [hb,← he]
  exact (Ports.port_annotate G₀ _ a i).trans (by
    rw [hd,(book).portNote_at trees G₀ hv b i u hu]
    rfl)

private theorem projected_port {U T D' Y' : Type} (G : System U T)
    (t : Ports.Tuple T D' Y') (i : Port) :
    ((Ports.system G D' Y').port t i).map Prod.fst = G.port t.1 i := by
  cases i <;> simp only [System.port,Ports.system] <;> cases G.kids t.1 <;> rfl

theorem joined {t v : e.plan.T} {ω ν : Ω} (ht : e.Origin t ω) (hv : e.Origin v ν)
    (i : Port) (he : e.plan.system.port t i = e.plan.system.port v .source) :
    e.seedAt t = e.seedAt v ∧
    ∀ {B : Type} (f : Ω → B),
      ((book).observations trees G₀ (e.seedAt v)).common
        ((G₀).src (e.plan.proj.tuple v)) f → f ω = f ν := by
  let u := (G₀).src (e.plan.proj.tuple v)
  have hc : (G₀).port (e.plan.proj.tuple t) i = some u := by
    have hh := congrArg (Option.map (Prod.fst : U₀ × N₀ × D → U₀)) he
    exact (projected_port G₀ (show Ports.Tuple Tuple (N₀ × D) Y from t) i).symm.trans hh
  obtain ⟨d,hd⟩ := e.port ht i hc
  obtain ⟨d',hd'⟩ := e.port hv .source (u := u) rfl
  have hh := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hd.symm.trans (he.trans hd')))).2).1
  have hs := congrArg Prod.fst hh
  change e.seedAt t = e.seedAt v at hs
  refine ⟨hs,?_⟩
  intro B f hf
  rw [hs] at hh
  exact ((book).observations trees G₀ (e.seedAt v)).retained u hf (congrArg Prod.snd hh)

theorem shared_seed {x : Flow.Tree e.plan.T} (hx : e.plan.system.Accepted x)
    (hw : Witnessed e.plan.draws x) {t : e.plan.T} (ht : 0 < x.count t) :
    e.seed x = e.seedAt t := by
  refine hx.2.propagate e.seedAt ?_ ht
  intro a b ha hb i he
  obtain ⟨_,hu⟩ := e.origin hw ha
  obtain ⟨_,hv⟩ := e.origin hw hb
  exact (e.joined hu hv _ he).1

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
