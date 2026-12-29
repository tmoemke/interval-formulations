/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SharedObservation
public import IntervalSums.StateOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Passing a local invariant through a common state

One can compare two contexts at the source without giving their
transcript types a common alphabet. A reflexive and transitive
relation suffices if two child occurrences are related whenever
their parents have the same context at the same port.
-/
namespace IntervalSums.Flow.System.Observation
open Classical
noncomputable section

variable {U V Ω : Type} {G : System U V} (d : G.Observation Ω) (u : U)
    (R : ∀ v, d.K v → ∀ w, d.K w → Prop)

def AtSource (ω : Ω) (v : V) := d.here ω v ∧ G.src v = u

def Inherited : Prop :=
  ∀ (p : V) (i : Port), G.port p i = some u → ∀ x y, d.here x p → d.here y p →
    d.key p x = d.key p y → ∀ v w, d.AtSource u x v → d.AtSource u y w →
      R v (d.key v x) w (d.key w y)

variable (hi : ∀ p i, G.port p i = some u → ∀ x, d.here x p → ∃ v, d.AtSource u x v)
    (hr : ∀ v j, R v j v j)
    (ht : ∀ v j w l z b, R v j w l → R w l z b → R v j z b)
    (hs : d.Inherited u R)

include hi ht hs in
theorem test (v : V) (j : d.K v) :
    d.common u (fun x => ∃ w, d.AtSource u x w ∧ R v j w (d.key w x)) := by
  intro p i hp x y hx hy he
  apply propext
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨z,hz⟩ := hi p i hp y hy
    exact ⟨z,hz,ht _ _ _ _ _ _ h (hs p i hp x y hx hy he w z hw hz)⟩
  rintro ⟨w,hw,h⟩
  obtain ⟨z,hz⟩ := hi p i hp x hx
  exact ⟨z,hz,ht _ _ _ _ _ _ h (hs p i hp y x hy hx he.symm w z hw hz)⟩

include hi hr ht hs in
theorem transport {x y : Ω} {v w : V} (hx : d.AtSource u x v)
    (hy : d.AtSource u y w) (he : d.token u x = d.token u y) :
    R v (d.key v x) w (d.key w y) := by
  have hp := d.retained u (d.test u R hi ht hs v (d.key v x)) he
  obtain ⟨z,hz,h⟩ := hp.mp ⟨v,hx,hr _ _⟩
  exact ht _ _ _ _ _ _ h (hs w .source (congrArg some hy.2) y y hy.1 hy.1 rfl z w hz hy)

end
end IntervalSums.Flow.System.Observation
