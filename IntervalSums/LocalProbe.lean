/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RawParallel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local tests for one installed tuple

An unused section has no draws and returns no tuple. On an occupied
section the probe chooses the raw tests and the private output.
The routing alone specifies which lists are visible on incident edges.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Flow Flow.System GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M : Type} {L : Layout n m P r e Ω J}

namespace GridFit.Section
variable (s : Section L) (base : ∀ b i, s.At b i) (T : Type)

def unused : L.Experiment T where
  view := s
  I := Empty
  finite := inferInstance
  eq := inferInstance
  X _ := Unit
  values _ := inferInstance
  draw i := i.elim
  normal i := i.elim
  raw _ _ := Input.empty (by show (∅ : Finset _).card ≤ 8; simp)
  inputs b i _ := base b i
  pack _ _ := none

theorem unused_test (ω : Ω) (f : T → ℝ) :
    (s.unused base T).choices.test ω f = 0 := by
  rw [Experiment.choices,Section.joint_test]
  simp [unused,Law.avg]

end GridFit.Section

namespace PatternRoles.Parallel
variable {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} {p : Parallel s roles c k h}

structure Probe (p : Parallel s roles c k h) (other : ∀ b i, p.All → s.At b i) (M : Type) where
  A : Type
  raw : ∀ b, p.All → s.Raw b
  extract : ∀ y, s.Results raw (p.inputs other) y → A
  save : p.All → (∀ j, p.Record j) → A → M

def Probe.empty (other : ∀ b i, p.All → s.At b i)
    (save : p.All → (∀ j, p.Record j) → M) : Probe p other M where
  A := Unit
  raw _ _ := Input.empty (by show (∅ : Finset _).card ≤ 8; simp)
  extract _ _ := ()
  save y z _ := save y z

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

def sample : L.Experiment (Ports.Tuple V D M) :=
  p.rawExperiment other probe.raw (p.draws μ v) (p.draws_normal μ v hμ hv) probe.extract
    (fun z y a => some (d.encode blank (fun z y => probe.save z y a) z y))

theorem sample_normal (ω : Ω) :
    (d.sample blank μ v hμ hv other probe).choices.test ω (fun _ => 1) = s.mass ω :=
  p.raw_normal other probe.raw (p.draws μ v) (p.draws_normal μ v hμ hv) probe.extract
    (fun z y a => d.encode blank (fun z y => probe.save z y a) z y) ω

def sample_realize (ω : Ω) (edge : ∀ u j, Law (E.X u j)) (hn : ∀ u j, (edge u j).Normal)
    (agree : d.Matches μ v ω edge) :
    (d.sample blank μ v hμ hv other probe).Realization (Ports.erase G D M) ω w (E.state edge hn) :=
  d.realizeRaw blank probe.save μ v hμ hv other probe.raw probe.extract ω edge hn agree

end Routing
end PatternRoles.Parallel
end
end IntervalSums.Upper.NamedKey
