/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnnotatedExperiment
public import IntervalSums.SourceTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common observations in the rounding sampler

The state stores the comparison seed together with all deterministic
information computable on every incident occurrence. These annotations
are attached after fixing the physical tests. Thus the layout and the
probabilities on the independent list draws remain unchanged.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.CatalogueData
open Classical Flow Flow.System PatternRoles Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V U D M : Type}
    (d : CatalogueData n m P r e Ω V) [DecidableEq V]
    (x : Ω → Flow.Tree V) (G : System U V)

def observations (b : PhysicalSeeds m P) : G.Observation Ω where
  K v := d.Key v b
  here ω v := 0 < (x ω).count v
  key v ω := d.pick ω v b

abbrev Note (m P : ℕ) (Ω : Type) := PhysicalSeeds m P × (Ω → Bool)

def stateNote (ω : Ω) (b : PhysicalSeeds m P) (u : U) : Note m P Ω :=
  (b,(d.observations x G b).token u ω)

def portNote (v : V) (b : PhysicalSeeds m P) (j : d.Key v b) (i : Port) : Note m P Ω :=
  (b,(d.observations x G b).tag v j i)

theorem portNote_at {v : V} {ω : Ω} (hv : 0 < (x ω).count v) (b : PhysicalSeeds m P)
    (i : Port) (u : U) (hu : G.port v i = some u) :
    d.portNote x G v b (d.pick ω v b) i = d.stateNote x G ω b u :=
  Prod.ext rfl ((d.observations x G b).tag_at u v i hu ω hv)

theorem joined {v v' : V} {ω ω' : Ω} (hv : 0 < (x ω).count v) (hv' : 0 < (x ω').count v')
    {b b' : PhysicalSeeds m P} {i i' : Port} {u : U}
    (hu : G.port v i = some u) (hu' : G.port v' i' = some u)
    (he : d.portNote x G v b (d.pick ω v b) i = d.portNote x G v' b' (d.pick ω' v' b') i') :
    b = b' ∧ ∀ {A : Type} (f : Ω → A), (d.observations x G b).common u f → f ω = f ω' := by
  have hb : b = b' := congrArg Prod.fst he
  subst b'
  exact ⟨rfl,fun f h => (d.observations x G b).join u (f := f) h
    (ω := ω) (ω' := ω') hu hu' hv hv' (congrArg Prod.snd he)⟩

variable (run : ∀ v b, d.Key v b → (d.layout x).Experiment (Ports.Tuple V D M))

def annotated (v : V) (b : PhysicalSeeds m P) (j : d.Key v b) :=
  (run v b j).annotate (d.portNote x G v b j)

def annotateAt (edge : U → Roles (U × D)) (ω : Ω) (b : PhysicalSeeds m P) (v : V)
    (hv : 0 < (x ω).count v)
    (a : (run v b (d.pick ω v b)).Realization (Ports.erase G D M) ω v edge) :
    (d.annotated x G run v b (d.pick ω v b)).Realization
      (Ports.erase G (Note m P Ω × D) M) ω v (Roles.annotate edge (d.stateNote x G ω b)) :=
  a.annotate _ _ (d.portNote_at x G hv b)

end
end IntervalSums.Upper.NamedKey.GridFit.CatalogueData
