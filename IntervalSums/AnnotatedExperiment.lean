/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SharedObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Attaching deterministic observations to an edge experiment

An annotation computed before the address draws can be added to all
three ports. Matching the state annotation is required only on the
particular sample and the ports which are present. No randomness is
needed for a state which carries just the annotation and no lists.
-/
namespace IntervalSums.Flow.System.Ports
open Classical
noncomputable section

variable {U V D M B : Type} (G : System U V)

def annotate (τ : Port → B) (t : Tuple V D M) : Tuple V (B × D) M :=
  (t.1,(τ .source,t.2.1),(τ .left,t.2.2.1),(τ .right,t.2.2.2.1),t.2.2.2.2)

theorem port_annotate (τ : Port → B) (t : Tuple V D M) (i : Port) :
    (system G (B × D) M).port (annotate τ t) i =
      ((system G D M).port t i).map (fun y => (y.1,τ i,y.2)) := by
  cases i <;> simp only [port,annotate,system] <;> cases G.kids t.1 <;> rfl

end
end IntervalSums.Flow.System.Ports

namespace IntervalSums.Upper.NamedKey.Layout
open Classical Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 4096
variable {n m P r e : ℕ} {Ω J U V D M B : Type} {L : Layout n m P r e Ω J}

def Roles.annotate (edge : U → Roles (U × D)) (f : U → B) (u : U) : Roles (U × B × D) :=
  { edge u with encode := fun y => (((edge u).encode y).1,f u,((edge u).encode y).2) }

namespace Experiment

def annotate (c : L.Experiment (Ports.Tuple V D M)) (τ : Port → B) :
    L.Experiment (Ports.Tuple V (B × D) M) :=
  { c with pack := fun y z => (c.pack y z).map (Ports.annotate τ) }

variable {c : L.Experiment (Ports.Tuple V D M)} {G : System U V}
    {ω : Ω} {v : V} {edge : U → Roles (U × D)}

def Realization.annotate (a : c.Realization (Ports.erase G D M) ω v edge)
    (τ : Port → B) (f : U → B)
    (h : ∀ i u, G.port v i = some u → τ i = f u) :
    (c.annotate τ).Realization (Ports.erase G (B × D) M) ω v (Roles.annotate edge f) where
  build y := Ports.annotate τ (a.build y)
  correct i hi := congrArg (Option.map (Ports.annotate τ)) (a.correct i hi)
  projects i hi := a.projects i hi
  uses i u hu := {
    role := (a.uses i u hu).role
    read := (a.uses i u hu).read
    marginal := (a.uses i u hu).marginal
    keeps := by
      intro j hj
      let g := fun y : U × D => (y.1,τ i,y.2)
      have ha := congrArg (Option.map g) ((a.uses i u hu).keeps j hj)
      refine (Ports.port_annotate G τ _ i).trans (ha.trans ?_)
      dsimp only [g,Option.map_some,Roles.annotate]
      rw [h i u hu]
      rfl }

end Experiment
end
end IntervalSums.Upper.NamedKey.Layout
