/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Keeping raw answers in a parallel experiment

A fixed extractor reads the simultaneous answers, including the raw
labels, before the local tuple is packed. The extracted value can enter
the private payload. The incident states still receive exactly the same
lists as in the paired experiment.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M A T : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m}
    {c : Fin 16 ↪ Fin e} {k : Distance m} (p : Parallel s roles c k h)

section
variable (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    [Fintype R] [DecidableEq R] [∀ j, Fintype (p.One j)]
    (draw : ∀ j, Law (p.One j)) (normal : ∀ j, (draw j).Normal)
    (extract : ∀ y, s.Results raw (p.inputs other) y → A)
    (pack : p.All → (∀ j, p.Record j) → A → Option T)

def rawExperiment : L.Experiment T where
  view := s
  I := R
  finite := inferInstance
  eq := inferInstance
  X := p.One
  values := inferInstance
  draw := draw
  normal := normal
  raw := raw
  inputs := p.inputs other
  pack y z := pack y (p.decode other raw y z) (extract y z)

theorem raw_test (ω : Ω) (f : T → ℝ) :
    (p.rawExperiment other raw draw normal extract pack).choices.test ω f =
      s.mass ω * (Law.together draw).avg (fun y =>
        (pack y (p.truth ω y) (extract y (s.labels raw (p.inputs other) ω y))).elim 0 f) := by
  change (s.joint raw (p.inputs other) (Law.together draw)
    (fun y z => pack y (p.decode other raw y z) (extract y z))).test ω f = _
  rw [Section.joint_test]
  simp_rw [p.correct]

/-- Every context retains its full mass if the constructor always succeeds. -/
theorem raw_normal (make : p.All → (∀ j, p.Record j) → A → T) (ω : Ω) :
    (p.rawExperiment other raw draw normal extract
      (fun y z a => some (make y z a))).choices.test ω (fun _ => 1) = s.mass ω := by
  rw [p.raw_test]
  exact (congrArg (s.mass ω * ·) (Law.together_normal draw normal)).trans (mul_one _)

attribute [local instance] Layout.Experiment.finite Layout.Experiment.eq Layout.Experiment.values

theorem raw_realized (ω : Ω) (build : p.All → T)
    (he : (Law.together draw).Supports fun y =>
      pack y (p.truth ω y) (extract y (s.labels raw (p.inputs other) ω y)) = some (build y)) :
    let a := p.rawExperiment other raw draw normal extract pack
    (Law.together a.draw).Supports fun y =>
      a.pack y (a.view.labels a.raw a.inputs ω y) = some (build y) := by
  change (Law.together draw).Supports (fun y =>
    pack y (p.decode other raw y (s.labels raw (p.inputs other) ω y))
      (extract y (s.labels raw (p.inputs other) ω y)) = some (build y))
  simp_rw [p.correct]
  exact he

end

namespace Routing
variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    (privateData : p.All → (∀ j, p.Record j) → A → M)
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)
    [Fintype R] [DecidableEq R]
    (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    (extract : ∀ y, s.Results raw (p.inputs other) y → A)
    (ω : Ω) (edge : ∀ u j, Law (E.X u j)) (hn : ∀ u j, (edge u j).Normal)

def realizeRaw (agree : d.Matches μ v ω edge) :
    (p.rawExperiment other raw (p.draws μ v) (p.draws_normal μ v hμ hv) extract
      (fun z y a => some (d.encode blank (fun z y => privateData z y a) z y))).Realization
      (Ports.erase G D M) ω w (E.state edge hn) := by
  let payload := fun z y => privateData z y (extract z (s.labels raw (p.inputs other) ω z))
  let a := d.realize blank payload μ v hμ hv other raw ω edge hn agree
  exact {
    build := a.build
    correct := p.raw_realized other raw (p.draws μ v) (p.draws_normal μ v hμ hv) extract
      (fun z y b => some (d.encode blank (fun z y => privateData z y b) z y)) ω
      a.build (fun _ _ => rfl)
    projects := a.projects
    uses := a.uses }

include hμ hv in
theorem raw_port_test (agree : d.Matches μ v ω edge) (i : Port) (f : U × D → ℝ) :
    (p.rawExperiment other raw (p.draws μ v) (p.draws_normal μ v hμ hv) extract
      (fun z y a => some (d.encode blank (fun z y => privateData z y a) z y))).choices.test ω
      (fun t => ((Ports.system G D M).port t i).elim 0 f) =
    s.mass ω * (G.port w i).elim 0 (fun u => ((E.state edge hn u).law).avg f) := by
  let a := d.realizeRaw blank privateData μ v hμ hv other raw extract ω edge hn agree
  exact (a.test _).trans (congrArg (s.mass ω * ·) (a.localDraw.port i f))

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel
