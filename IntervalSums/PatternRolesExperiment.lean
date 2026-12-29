/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesParallel
public import IntervalSums.SourceLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A joint experiment with varying list sizes

Each local computation has its own distribution. The tuple constructor
can inspect the complete array of decoded pairs. This also specializes
to the physical layer views with a fixed set of verification tests.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J T : Type} {L : Layout n m P r e Ω J}

namespace Parallel
variable {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)
    (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    [Fintype R] [DecidableEq R] [∀ j, Fintype (p.One j)]
    (draw : ∀ j, Law (p.One j)) (normal : ∀ j, (draw j).Normal)
    (pack : p.All → (∀ j, p.Record j) → Option T)

def experiment : L.Experiment T where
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
  pack y z := pack y (p.decode other raw y z)

theorem test (ω : Ω) (f : T → ℝ) :
    (p.experiment other raw draw normal pack).choices.test ω f =
      s.mass ω * (Law.together draw).avg
        (fun y => (pack y (p.truth ω y)).elim 0 f) := by
  change (s.joint raw (p.inputs other) (Law.together draw)
    (fun y z => pack y (p.decode other raw y z))).test ω f = _
  rw [Section.joint_test]
  simp_rw [p.correct]

attribute [local instance] Layout.Experiment.finite Layout.Experiment.eq Layout.Experiment.values

theorem realized (ω : Ω) (build : p.All → T)
    (he : (Law.together draw).Supports fun y => pack y (p.truth ω y) = some (build y)) :
    let a := p.experiment other raw draw normal pack
    (Law.together a.draw).Supports fun y =>
      a.pack y (a.view.labels a.raw a.inputs ω y) = some (build y) := by
  change (Law.together draw).Supports (fun y => pack y
    (p.decode other raw y (s.labels raw (p.inputs other) ω y)) = some (build y))
  simp_rw [p.correct]
  exact he

end Parallel

variable {Z : Type} (gate : Ω → Prop) (A : Fin e → Layer m P Ω Z)
    (header : Fin e → Context n m P r)
    (roles : R ↪ Role m) (c : Fin 16 ↪ Fin e) (k : Distance m)
    (ha : ∀ j, Active k h (roles j))
    (hf : ∀ j a, let w := coordinate c k h (roles j) a
      ((A w.1).atCell w.2).Fits (q k h (roles j)) (roles j).1.val (roles j).2.2.val)
    (X I C : R → Type) (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, (I j ⊕ C j) ≃ Fin (slots (q k h (roles j)) (roles j).1.val (roles j).2.2.val))

def layers (z : Z) : Parallel (Layer.view gate A header z) roles c k h where
  active := ha
  ord j a := (hf j a z).1
  allow j a := (hf j a z).2
  X := X
  I := I
  C := C
  cut := cut
  order := order

namespace Schedule
variable {H D : ℕ} {Y S F M B : Type} {Q : Instance n Y S F M}
    (d : Schedule Q H D m B) (s : Decorated.State n H D S B)

def index : d.Local s ↪ Role m := ⟨Subtype.val,Subtype.val_injective⟩

theorem active (j : d.Local s) : Active (d.distances s) s.1.level.val (d.index s j) :=
  j.property.1

def coordinates (c : Fin 16 ↪ Fin e) : d.Local s × Bool ↪ Fin e × Source m :=
  paired (d.index s) c (d.distances s) s.1.level.val

end Schedule

namespace Schedule
variable {H D K : ℕ} {Y S F M B : Type} {Q : Instance n Y S F M}
    {X : Fin n → Y → ℕ} {δ : ℝ} {W : Decorated.Rules B}
    {turn : B → Fin (2^K)} {s v : Decorated.State n H D S B}
    (d : Schedule Q H D m B)
    {t : Decorated.Tuple Q X δ H D W} [DecidableEq (Decorated.Tuple Q X δ H D W)]
    {x : Flow.Tree (Decorated.Tuple Q X δ H D W)}

open Decorated Flow.System in
theorem parameters (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar Q X δ H D W).Valid s x)
    (ht : 0 < x.count t) (i : Port) (hi : (grammar Q X δ H D W).port t i = some v)
    (j : d.Incoming v) :
    let u := (d.atPort hK hw hd hx ht i hi j).val
    u.2 = j.val.val.2 ∧
    q (d.distances (src t)) (src t).1.level.val u =
      q (d.distances v) v.1.level.val j.val.val ∧
    ∀ a, distance (d.distances (src t)) (src t).1.level.val u a =
      distance (d.distances v) v.1.level.val j.val.val a := by
  by_cases he : src t = v
  · subst v
    simp [atPort,fromSource]
  · have hh := (port_cases i hi).resolve_left he
    have hg := occupied hw hx ht hh
    obtain ⟨z,hz⟩ := j.property.2
    have hl := hz.1
    have hk : Agrees (d.distances v) (d.distances (src t)) v.1.level.val := by
      rw [hd]
      exact inherited hK hg.1 hg.2 hl
    simp only [atPort,dif_neg he,atChild,dif_neg hl,fromChild,Function.Embedding.coeFn_mk]
    rw [(hg.1 hl).2.1]
    exact ⟨rfl,congrArg (fun e => (2 : ℕ)^e) (common_parent hk j.val),
      distance_parent hk j.val⟩

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
