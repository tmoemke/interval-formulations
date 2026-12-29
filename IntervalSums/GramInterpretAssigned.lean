/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretEdges
public import IntervalSums.CatalogueObservation
public import IntervalSums.OccurrenceOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realized experiments on legal trees

At each occupied tuple a common seed and a realized local experiment
determine the enlarged tuple. The notes preserve the common
observations of adjacent tuples. The sampler evaluates the resulting
score and gives a local witness to each positive tuple occurrence.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.Layout

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M r e : ℕ} [NeZero e] {S A I Z C D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)]

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "G₀" => base P V k
local notation "N₀" => CatalogueData.Note m M Ω

namespace Enlarged

variable (d : CatalogueData n m M r e (Legal (base P V k)) (Choice P V k))
    (run : ∀ v b, d.Key v b →
      (d.layout (fun ω : Legal (base P V k) => ω.val)).Experiment (Ports.Tuple (Choice P V k) D Y))
    (view : ∀ v b j, (run v b j).view = d.atKey (fun ω : Legal (base P V k) => ω.val) v b j)
    (E : EdgeFormat (Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))) D)
    (edge : Legal (base P V k) → PhysicalSeeds m M → ∀ u j, Law (E.X u j))
    (hn : ∀ ω b u j, (edge ω b u j).Normal)
    (real : ∀ ω : Legal (base P V k), ∀ v, 0 < ω.val.count v → ∀ b,
      (run v b (d.pick ω v b)).Realization (Ports.erase (base P V k) D Y) ω v
        (E.state (edge ω b) (hn ω b)))

def assignment :=
  d.assemble trees (d.annotated trees G₀ run) view (Law.uniform (PhysicalSeeds m M))
    (Ports.erase G₀ (N₀ × D) Y)
    (fun ω => ω.property)
    (fun ω v hv => (Ordinary.once (eraseProjection (rules k)) v ω.property).resolve_left hv.ne')
    (Law.uniform_normal _)
    (fun ω b => Roles.annotate (E.state (edge ω b) (hn ω b)) (d.stateNote trees G₀ ω b))
    (fun ω _ _ _ => ω.property.1)
    (fun ω v hv b => d.annotateAt trees G₀ run _ ω b v hv (real ω v hv b))

local notation "A₀" => assignment d run view E edge hn real
local notation "Tuple₀" => Ports.Tuple Tuple (N₀ × D) Y

variable [Fintype (Legal (base P V k))] [Fintype S] [Fintype A] [Fintype D] [Fintype Y]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ}
    (ho : ∀ j, Observable (measurements P V B)
      (fun ω => (d.layout (fun x : Legal (base P V k) => x.val)).records ω j))
    (hs : Admissible P V m B s)

local notation "F₀" => feasible (A₀).edges ho hs

theorem assignment_score (f : Tuple₀ → ℝ) :
    (F₀).law.avg (Flow.Tree.total f) =
      eval s (fun ω => ∑ v, (Law.uniform (PhysicalSeeds m M)).avg fun b =>
        (d.annotated trees G₀ run v b (d.pick ω v b)).choices.test ω f) := by
  rw [score (A₀).edges ho hs]
  apply congrArg (eval s)
  funext ω
  exact sum_congr rfl fun v _ =>
    d.test trees (d.annotated trees G₀ run) view (Law.uniform (PhysicalSeeds m M)) ω v f

theorem assignment_witness (i : (F₀).law.Ω) (hi : 0 < (F₀).law.weight i)
    (t : Tuple₀) (ht : 0 < ((F₀).law.draw i).count t) :
    ∃ ω : Ω, 0 < s ω ∧ ∃ (hv : 0 < ω.val.count t.1) (b : PhysicalSeeds m M)
        (j : (real ω t.1 hv b).localDraw.all.law.Ω),
        0 < (real ω t.1 hv b).localDraw.all.law.weight j ∧
        Ports.annotate (d.portNote trees G₀ t.1 b (d.pick ω t.1 b))
          ((real ω t.1 hv b).localDraw.all.law.draw j) = t :=
  local_witness ho hs A₀ i hi t ht

end Enlarged
end
end IntervalSums.TurnRead.Physical.Build
