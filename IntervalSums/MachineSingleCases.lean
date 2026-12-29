/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a request for a transition coefficient

Both children are optional. The unused case with only a left child
has weight zero. This permits a Cartesian product of the two domains.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable {q : (i : ι) → Q i} {t : (i : ι) → T i}
    {a b : (i : ι) → Option (Q i)}

theorem Fixed.coefficient (h : Fixed R x e A qs f)
    (ht : PT R x (fun i => e i (t i))) (hq : PT R x (fun i => f i (q i)))
    (ha : PT R x (fun i => Catalog.opt (f i) (a i)))
    (hb : PT R x (fun i => Catalog.opt (f i) (b i))) :
    PT R x (fun i => ratField (weight (A i) (q i) (t i,a i,b i))) := by
  apply ha.byOption
  · intro κ ix ea
    apply (hb.pull ix).byOption
    · intro κ' j eb
      let g := ix ∘ j
      exact (h.leaf g _ _ _ (PT.id (ht.input.pull g)) (ht.pull g) (hq.pull g)).eq
        (fun i => by simp only [Function.comp_apply,ea,eb,g,weight])
    · intro κ' j w eb hw
      let g := ix ∘ j
      exact (h.unary g _ _ _ w (PT.id hw.input) (ht.pull g) (hq.pull g) hw).eq
        (fun i => by simp only [Function.comp_apply,ea,eb,g,weight])
  · intro κ ix u ea hu
    apply (hb.pull ix).byOption
    · intro κ' j eb
      exact (PT.const (hu.input.pull j) (ratField 0)).eq
        (fun i => by simp only [Function.comp_apply,ea,eb,weight])
    · intro κ' j w eb hw
      let g := ix ∘ j
      exact (h.split g _ _ _ _ w (PT.id hw.input) (ht.pull g) (hq.pull g)
        (hu.pull j) hw).eq (fun i => by simp only [Function.comp_apply,ea,eb,g,weight])

variable [∀ i, DecidableEq (Q i)] {id : ι → Tape}

def prefixState {V : Type} [DecidableEq V] (k : Tape) (s : Input V) (q : V) :=
  Frame.encode k (number s q)

theorem Fixed.reference (h : Fixed R x e A qs f) (hid : PT R x id)
    (ht : PT R x (fun i => Catalog.opt (f i) (a i))) :
    PT R x (fun i => Named.child ((a i).map (prefixState (id i) (qs i)))) := by
  apply ht.byOption
  · intro κ ix ea
    exact (PT.const (hid.input.pull ix) (Named.child none)).eq
      (fun i => by rw [Function.comp_apply,ea]; rfl)
  · intro κ ix w ea hw
    have qnum := (h.states.pull ix).number hw (fun i => h.inj (ix i))
    exact (some_pt ((hid.pull ix).pair qnum)).eq
      (fun i => by rw [Function.comp_apply,ea]; rfl)

end IntervalSums.Machine.Single
