/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalKeys

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Saving the verification scan without changing any edge law

The experiment already knows the transcript on its own tuple. Keeping
that transcript as private data ensures that all origins of a positive
tuple answer a retained pivot in the same way. The printed tests and
the state space of the enlarged grammar stay unchanged.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData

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

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "N₀" => CatalogueData.Note m M (Legal (TurnRead.base P V k))

attribute [local instance] Frame.finite

abbrev Scan := Σ v : Choice P V k, Σ b : PhysicalSeeds m M, (book).Key v b

instance scanFinite [Fintype (Choice P V k)] : Fintype e.Scan := by
  unfold Scan
  infer_instance

def withScan : PacketExperiment (k := k) P V μ hμ mode hn m M D (e.Scan × Y) where
  verify := e.verify
  search := e.search
  run v b j := (e.run v b j).saved (show e.Scan from ⟨v,b,j⟩)
  view := e.view
  format := e.format
  edge := e.edge
  normal := e.normal
  real ω v hv b := (e.real ω v hv b).saved _

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "exp₀" => e.withScan.withKeys
local notation "plan" => (exp₀).plan
local notation "v₀" => (plan).proj.tuple

def scanAt (t : (plan).T) : e.Scan :=
  (show Ports.Tuple (Choice P V k) (N₀ × D) (Key n m M × e.Scan × Y) from t).2.2.2.2.2.1

theorem scanAt_eq {t : (plan).T} {ω : Legal (TurnRead.base P V k)} (ht : (exp₀).Origin t ω) :
    e.scanAt t = ⟨v₀ t,(exp₀).seedAt t,(book).pick ω (v₀ t) ((exp₀).seedAt t)⟩ := by
  obtain ⟨hv,b,j,hj,he⟩ := ht
  have hb : (exp₀).seedAt t = b := congrArg (exp₀).seedAt he.symm
  rw [hb]
  exact congrArg e.scanAt he.symm

theorem same_pick {t : (plan).T} {ω ν : Legal (TurnRead.base P V k)}
    (ht : (exp₀).Origin t ω) (ht' : (exp₀).Origin t ν) :
    (book).pick ω (v₀ t) ((exp₀).seedAt t) = (book).pick ν (v₀ t) ((exp₀).seedAt t) := by
  have h := (e.scanAt_eq ht).symm.trans (e.scanAt_eq ht')
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
