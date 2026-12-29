/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTransfer
public import IntervalSums.GramLegalTallySplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recording the actual key on the sampled tuple

Store the header and the common seed privately in each experiment.
This leaves the child states and all edge laws unchanged. Every
positive label now has a witness for its full key, even when the
printed LP uses the compressed tests.
-/
namespace IntervalSums.Upper.NamedKey.Layout.Experiment
open Flow Flow.System
noncomputable section

variable {n m M r e : ℕ} {Ω J U V D Y W : Type} {L : Layout n m M r e Ω J}

def keep (w : W) (t : Ports.Tuple V D Y) : Ports.Tuple V D (W × Y) :=
  (t.1,t.2.1,t.2.2.1,t.2.2.2.1,w,t.2.2.2.2)

def saved (c : L.Experiment (Ports.Tuple V D Y)) (w : W) :
    L.Experiment (Ports.Tuple V D (W × Y)) :=
  { c with pack := fun y z => (c.pack y z).map (keep w) }

variable {c : L.Experiment (Ports.Tuple V D Y)} {G : System U V}
    {ω : Ω} {v : V} {edge : U → Roles (U × D)}

def Realization.saved (a : c.Realization (Ports.erase G D Y) ω v edge) (w : W) :
    (c.saved w).Realization (Ports.erase G D (W × Y)) ω v edge where
  build y := keep w (a.build y)
  correct i hi := congrArg (Option.map (keep w)) (a.correct i hi)
  projects i hi := a.projects i hi
  uses i u hu := {
    role := (a.uses i u hu).role
    read := (a.uses i u hu).read
    marginal := (a.uses i u hu).marginal
    keeps := (a.uses i u hu).keeps }

end
end IntervalSums.Upper.NamedKey.Layout.Experiment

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

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

def withKeys : PacketExperiment (k := k) P V μ hμ mode hn m M D (Key n m M × Y) where
  verify := e.verify
  search := e.search
  run v b j := (e.run v b j).saved (j.1,b)
  view := e.view
  format := e.format
  edge := e.edge
  normal := e.normal
  real ω v hv b := (e.real ω v hv b).saved _

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple
local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
theorem origin_of_mass (ω : Ω) (t : e.plan.T) (ht : 0 < Layout.Choices.mass e.plan.draws ω t) :
    e.Origin t ω :=
  local_witness_of_mass (assignment book e.run e.view e.format e.edge e.normal e.real) ω t ht

def savedKey (t : (plan).T) : Key n m M :=
  (show Ports.Tuple Tuple (N₀ × D) (Key n m M × Y) from t).2.2.2.2.1

theorem savedKey_witness (t : (plan).T) (ω : Ω)
    (ht : 0 < Layout.Choices.mass (plan).draws ω t) (hl : (Decorated.src (v₀ t)).2 ≠ none) :
    Tally.LocalKey μ hμ mode hn (v₀ t) (e.savedKey t) := by
  obtain ⟨hv,b,j,hj,he⟩ := e.withKeys.origin_of_mass ω t ht
  refine ⟨ω,⟨hv,hl⟩,?_⟩
  exact congrArg (fun y => (e.savedKey y).1) he.symm

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
