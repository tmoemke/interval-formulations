/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NotedSampler
public import IntervalSums.SavedDraw
public import IntervalSums.ListAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering an occupied local packet from the signed sampler

The witness records the whole paired draw, the truth of every list
and the value of the raw tests. Each present port carries the state
observation for this witness and the sheet of its saved records.
The shifted word witnessing one tuple may differ from its neighbor's.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Flow Flow.System GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M B S T X : Type}
    {L : Layout n m P r e Ω J}

def Drawn (d : Law X) (x : X) : Prop :=
  ∃ i : d.Ω, 0 < d.weight i ∧ d.draw i = x

namespace Layout.Experiment
attribute [local instance] Experiment.finite Experiment.eq Experiment.values

def Reported (c : L.Experiment T) (ω : Ω) (t : T) : Prop :=
  ∃ y, Drawn (Law.together c.draw) y ∧
    c.pack y (c.view.labels c.raw c.inputs ω y) = some t

theorem Realization.reported {c : L.Experiment T} {H : System S T} {G : System U V}
    {p : Projection H G} {ω : Ω} {v : V} {edge : U → Roles S}
    (a : c.Realization p ω v edge) {t : T} (j : a.localDraw.all.law.Ω)
    (hj : 0 < a.localDraw.all.law.weight j) (he : a.localDraw.all.law.draw j = t) :
    c.Reported ω t := by
  subst t
  exact ⟨_,⟨j,hj,rfl⟩,a.correct j hj⟩

end Layout.Experiment

namespace PatternRoles.Parallel
variable {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} {p : Parallel s roles c k h} {other : ∀ b i, p.All → s.At b i}

def Probe.answer (probe : p.Probe other M) (ω : Ω) (y : p.All) :=
  probe.extract y (s.labels probe.raw (p.inputs other) ω y)

namespace Routing
variable {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)
    [Fintype R] [DecidableEq R]
    (other : ∀ b i, p.All → s.At b i) (probe : Probe p other M)

theorem sample_reported (τ : Port → B) (ω : Ω) (t : Ports.Tuple V (B × D) M)
    (ht : ((d.sample blank μ v hμ hv other probe).annotate τ).Reported ω t) :
    ∃ y : p.All, Drawn (Law.together (p.draws μ v)) y ∧
      Ports.annotate τ (d.encode blank (fun z r => probe.save z r (probe.answer ω y))
        y (p.truth ω y)) = t := by
  obtain ⟨y,hy,he⟩ := ht
  change some (Ports.annotate τ
    (d.encode blank (fun z r => probe.save z r (probe.answer ω y))
      y (p.decode other probe.raw y (s.labels probe.raw (p.inputs other) ω y)))) = some t at he
  rw [p.correct] at he
  exact ⟨y,hy,Option.some.inj he⟩

end Routing
end PatternRoles.Parallel
end
end IntervalSums.Upper.NamedKey

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

abbrev PacketTuple (W : Type) :=
  Ports.Tuple (Choice P V k) (envAt) (Packet P V hε hε' μ hμ weighted hn α raw W)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "joint" => packetDraw P V hε hε' μ hμ weighted hn α raw
local notation "sides" => sideLaw P V hε hε' μ hμ weighted hn weight
local notation "valuesAt" => valueLaw P V hε hε' μ hμ weighted hn weight
local notation "sheet" => listSheet P V hε hε' μ hμ weighted hn weight α hk

structure PacketWitness (ω : Samples P V) (t : fullTuple) : Prop where
  tuple : t.1 = t.2.2.2.2.tuple
  occurs : 0 < (trees ω).count t.2.2.2.2.tuple
  key : t.2.2.2.2.key = (cat).pick ω t.2.2.2.2.tuple t.2.2.2.2.seed
  truth : let p := t.2.2.2.2
    p.records = (joint p.location).truth ω p.draw
  positive : let p := t.2.2.2.2
    Drawn (Law.together ((joint p.location).draws (sides p.tuple p.context)
      (valuesAt p.tuple p.context))) p.draw
  extra : let p := t.2.2.2.2
    let a := probe p.tuple p.context p.transcript
    p.extra = a.save p.draw p.records (a.answer ω p.draw)
  port : let p := t.2.2.2.2
    ∀ i u (hi : (G₀).port p.tuple i = some u),
      (Ports.system G₀ (envAt) (saved)).port t i =
        some (u,(cat).stateNote trees G₀ ω p.seed u,
          sheet p.tuple p.context raw p.transcript ⟨ω,occurs⟩ i u hi p.records)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

set_option maxHeartbeats 850000 in
theorem packet_of_local (ω : Samples P V) (v : Choice P V k)
    (hv : 0 < (trees ω).count v) (b : PhysicalSeeds m M) (t : fullTuple)
    (ht : ((cat).annotated trees G₀ runs v b ((cat).pick ω v b)).Reported ω t) :
    witness ω t := by
  let j := (cat).pick ω v b
  let w : Key n m M := (j.1,b)
  let z := j.2
  let τ := (cat).portNote trees G₀ v b j
  have vp : Picked P V k hε hε' v := ⟨ω,hv⟩
  change ((runAt P V hε hε' μ hμ weighted hn weight α hk v w raw z
    (lifted v w z)).annotate τ).Reported ω t at ht
  rw [runAt,dif_pos vp] at ht
  obtain ⟨y,hy,he⟩ := Parallel.Routing.sample_reported _ _ _ _ _ _ _ _ _ _ _ ht
  subst t
  refine ⟨rfl,hv,rfl,rfl,hy,rfl,?_⟩
  intro p i u hi
  change (G₀).port v i = some u at hi
  rw [Ports.port_annotate,Parallel.Routing.port _ _ _ _ _ i u hi,Option.map_some]
  have hτ : τ i = (cat).stateNote trees G₀ ω b u := (cat).portNote_at trees G₀ hv b i u hi
  rw [hτ]
  rfl

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp

/-- An occupied tuple in any positive sample has a single local witness
for its saved addresses, labels, raw answer, and all incident states. -/
theorem packet_witness (i : (F₀).law.Ω) (hi : 0 < (F₀).law.weight i)
    (t : fullTuple) (hc : 0 < ((F₀).law.draw i).count t) :
    ∃ ω, witness ω t := by
  obtain ⟨ω,hv,b,j,hj,he⟩ :=
    (cat).noted_sample_witness hε hε' runs views shape edgeOf edgeNormal realAt
      x₀ score a g s ht hp i hi t hc
  let r := (cat).annotateAt trees G₀ runs _ ω b t.1 hv (realAt ω t.1 hv b)
  exact ⟨ω,packet_of_local P V hε hε' μ hμ weighted hn weight α hk raw probe
    ω t.1 hv b t (r.reported j hj he)⟩

end
end IntervalSums.TurnRead.Physical
