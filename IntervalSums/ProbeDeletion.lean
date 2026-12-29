/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LocalProbe
public import IntervalSums.AnnotatedExperiment
public import IntervalSums.RoleFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying with all outgoing lists and local observations retained

The payload may keep the full input, the private results and the
answers from a simultaneous raw probe. We only require the retained
test to depend on the outgoing lists once this context is fixed.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M B : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} {p : Parallel s roles c k h}

namespace Routing
variable {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)
    (other : ∀ b i, p.All → s.At b i) (probe : Probe p other M) (τ : Port → B)

local notation "observed" => Experiment.annotate (d.sample blank μ v hμ hv other probe) τ


def reportTuple (z : p.All) (y : ∀ j, p.Record j) (a : probe.A) :=
  Ports.annotate τ (d.encode blank (fun z y => probe.save z y a) z y)

local notation "reported" => reportTuple d blank other probe τ

theorem sample_test (ω : Ω) (f : Ports.Tuple V (B × D) M → ℝ) :
    (observed).choices.test ω f =
      s.mass ω * (Law.together (p.draws μ v)).avg (fun z =>
        f (reported z (p.truth ω z) (probe.extract z (s.labels probe.raw (p.inputs other) ω z)))) := by
  rw [Experiment.choices,Section.joint_test]
  change s.mass ω * (Law.together (p.draws μ v)).avg (fun z =>
      f (reported z (p.decode other probe.raw z (s.labels probe.raw (p.inputs other) ω z))
        (probe.extract z (s.labels probe.raw (p.inputs other) ω z)))) = _
  simp_rw [p.correct]

theorem sample_kept (ω : Ω) (a : R)
    (f g : Ports.Tuple V (B × D) M → ℝ) (read : p.Pick a → ℝ)
    (retained : (∀ j, p.Out j) → ℝ)
    (hf : ∀ z y b, f (reported z y b) = read (z a).sel)
    (hg : ∀ z y b, g (reported z y b) = retained (fun j => (y j).children)) :
    (observed).choices.test ω (fun t => f t * g t) =
      (p.selectors μ a).avg read * (observed).choices.test ω g := by
  rw [sample_test,sample_test]
  simp only [hf,hg]
  rw [p.delete μ v hμ hv ω a read retained,mul_left_comm]

variable {C Y : Type} [DecidableEq Y] (key : Ports.Tuple V (B × D) M → Y) (b : Y)

theorem sample_miss
    (hm : ∀ z y r, key (reported z y r) ≠ b)
    (sel : Ports.Tuple V (B × D) M → C) (L₀ : Law C) :
    (observed).choices.Fixed key b sel L₀ := by
  intro ω f
  rw [sample_test,sample_test]
  simp [hm,Law.avg]

theorem sample_hit (a : R) (sel : Ports.Tuple V (B × D) M → p.Pick a)
    (hr : ∀ z y r, sel (reported z y r) = (z a).sel)
    (out : (∀ j, p.Out j) → Y)
    (he : ∀ z y r, key (reported z y r) = out (fun j => (y j).children)) :
    (observed).choices.Fixed key b sel (p.selectors μ a) := by
  intro ω f
  simpa only [mul_ite,mul_one,mul_zero] using
    d.sample_kept blank μ v hμ hv other probe τ ω a (fun t => f (sel t))
      (fun t => if key t = b then 1 else 0) f (fun y => if out y = b then 1 else 0)
      (fun z y r => congrArg f (hr z y r)) (fun z y r => by simp only [he])

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel
