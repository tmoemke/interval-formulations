/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the tape of one weighted tree automaton

The numbering of states is derived from the order supplied by the
local procedure. The same order is used when printing transitions.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (T i)]
    {ts : (i : ι) → Input (T i)} {id : ι → Tape} {q : (i : ι) → Q i}

def requestName {T Q : Type} (e : T → Tape) (f : Q → Tape) :=
  pairKey e (pairKey (Catalog.opt f) (Catalog.opt f))

theorem Fixed.request {v : (i : ι) → Request (T i) (Q i)}
    (h : Fixed R x e A qs f) (hid : PT R x id)
    (ht : PT R x (fun i => table (e i) (ts i).data)) (he : ∀ i, Function.Injective (e i))
    (hq : PT R x (fun i => f i (q i)))
    (hv : PT R x (fun i => requestName (e i) (f i) (v i))) :
    PT R x (fun i => Frame.encode (address (ts i) (prefixState (id i) (qs i)) (v i))
      (ratField (weight (A i) (q i) (v i)))) := by
  unfold requestName pairKey at hv
  have lab := ht.number hv.left he
  have left := h.reference hid hv.right.left
  have right := h.reference hid hv.right.right
  exact (lab.pair (left.pair right)).pair (h.coefficient hv.left hq hv.right.left hv.right.right)

theorem Fixed.vertex (h : Fixed R x e A qs f) (hid : PT R x id)
    (ht : PT R x (fun i => table (e i) (ts i).data)) (he : ∀ i, Function.Injective (e i))
    (hq : PT R x (fun i => f i (q i))) :
    PT R x (fun i => ReaderData.vertex
      (encodeVertex (ts i) (qs i) (prefixState (id i) (qs i)) (A i) (q i))) := by
  let l := fun i => (requests (ts i) (qs i)).data
  let ix := fun j : StepIndex l => j.1
  have req : PT R x (fun i => table (requestName (e i) (f i)) (l i)) :=
    ht.depProduct (h.states.optionRows.depProduct h.states.optionRows)
  have z := req.localInput
  have a := (h.pull ix).comp z.right
  have b := a.request (z.right.comp (hid.pull ix)) (z.right.comp (ht.pull ix))
    (fun j => he (ix j)) (z.right.comp (hq.pull ix)) z.left
  exact (hid.pair (h.states.number hq h.inj)).pair
    ((h.final _ _ _ (PT.id hq.input) hq).pair
      (req.mapRows (f := fun _ => pairKey _root_.id ratField) _ b))

def localReader {T Q : Type} [DecidableEq T] [DecidableEq Q] (A : Automaton T Q)
    (ts : Input T) (qs : Input Q) (id : Tape) :=
  qs.data.map (encodeVertex ts qs (prefixState id qs) A)

theorem Fixed.reader (h : Fixed R x e A qs f) (hid : PT R x id)
    (ht : PT R x (fun i => table (e i) (ts i).data)) (he : ∀ i, Function.Injective (e i)) :
    PT R x (fun i => ReaderData.reader (localReader (A i) (ts i) (qs i) (id i))) := by
  let ix := fun j : StepIndex (fun i => (qs i).data) => j.1
  have z := h.states.localInput
  have b := ((h.pull ix).comp z.right).vertex (z.right.comp (hid.pull ix))
    (z.right.comp (ht.pull ix)) (fun j => he (ix j)) z.left
  exact h.states.mapRows (f := fun _ => ReaderData.vertex)
    (fun i => encodeVertex (ts i) (qs i) (prefixState (id i) (qs i)) (A i)) b

end IntervalSums.Machine.Single
