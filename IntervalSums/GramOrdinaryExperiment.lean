/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOrdinarySeed
public import IntervalSums.GramInterpretAssigned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Packet plans built from annotated tuple experiments

The shared comparison seed is read at the source port of the root.
The annotation supplies this value even when an experiment has no
random list entries.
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

set_option genInjectivity false in
structure PacketExperiment (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n)
    (m M : ℕ) (D Y : Type) where
  verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy
  search : ∀ (v : Choice P V k) (_ : Key n m M),
    Reserved (distances P V m v) (level P V v) → Bool → Policy
  run : ∀ v b, (legalInstall P V μ hμ mode hn m M verify search).catalogue.Key v b →
    ((legalInstall P V μ hμ mode hn m M verify search).catalogue.layout
      (fun ω : Legal (base P V k) => ω.val)).Experiment (Ports.Tuple (Choice P V k) D Y)
  view : ∀ v b j, (run v b j).view =
    (legalInstall P V μ hμ mode hn m M verify search).catalogue.atKey
      (fun ω : Legal (base P V k) => ω.val) v b j
  format : EdgeFormat (Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))) D
  edge : Legal (base P V k) → PhysicalSeeds m M → ∀ u j, Law (format.X u j)
  normal : ∀ ω b u j, (edge ω b u j).Normal
  real : ∀ ω : Legal (base P V k), ∀ v, 0 < ω.val.count v → ∀ b,
    (run v b ((legalInstall P V μ hμ mode hn m M verify search).catalogue.pick ω v b)).Realization
      (Ports.erase (base P V k) D Y) ω v (format.state (edge ω b) (normal ω b))

namespace PacketExperiment

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "A₀" => assignment book e.run e.view e.format e.edge e.normal e.real

def plan : PacketPlan (k := k) P V μ hμ mode hn m M where
  verify := e.verify
  search := e.search
  U := U₀ × N₀ × D
  T := Ports.Tuple Tuple (N₀ × D) Y
  states := inferInstance
  labels := inferInstance
  eqU := inferInstance
  eqT := inferInstance
  system := Ports.system G₀ (N₀ × D) Y
  proj := Ports.erase G₀ (N₀ × D) Y
  draws := (book).choices trees ((book).annotated trees G₀ e.run)
    (Law.uniform (PhysicalSeeds m M))
  edges := (A₀).edges

def seed (x : Flow.Tree e.plan.T) : PhysicalSeeds m M :=
  (show Ports.Tuple Tuple (N₀ × D) Y from x.top).2.1.1.1

theorem uniform : e.plan.UniformSeed e.seed := by
  refine e.plan.uniformSeed_of_assignment A₀
    (fun t => (show Ports.Tuple Tuple (N₀ × D) Y from t).2.1.1.1) rfl ?_
  intro ω v hv b j hj
  rfl

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
