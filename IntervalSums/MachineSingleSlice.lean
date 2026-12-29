/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleBlock
public import IntervalSums.MachineSingleOps
public import IntervalSums.GramSliceMark

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The three-state automaton for a marked subtree -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

open Automaton

def sliceCode := Catalog.opt (fun b : Bool => [b])

theorem selectSlice {u : ι → SliceState} (h : PT R x (fun i => sliceCode (u i)))
    (f : ι → SliceState → Tape) (g : ∀ q, PT R x (fun i => f i q)) :
    PT R x (fun i => f i (u i)) := by
  let a := fun q => h.same (PT.const h.input (sliceCode q))
  exact ((a none).ite (g none) ((a (some false)).ite (g (some false)) (g (some true)))).eq
    (fun i => by rcases u i with _|(_|_) <;> rfl)

theorem Prepared.slice {u v : (i : ι) → T i → ℚ} (hx : Short R x)
    (hu : Observe R x e u) (hv : Observe R x e v) :
    Prepared R x e (fun i => Automaton.slice (u i) (v i)) := by
  refine ⟨fun _ => optOrder flags,fun _ => sliceCode,?_⟩
  constructor
  · exact fun _ => Catalog.opt_inj (fun _ _ h => (List.cons.inj h).1)
  · exact PT.const hx _
  · intro κ ix y q hy hq
    apply selectSlice hq (fun i q => ratField ((Automaton.slice (u (ix i)) (v (ix i))).final q))
    rintro (_|(_|_)) <;> first | exact PT.const hy.input (ratField 0) | exact PT.const hy.input (ratField 1)
  · intro κ ix y t q hy ht hq
    have g := hv ix y t hy ht
    have r := (hu ix y t hy ht).mulRat g
    apply selectSlice hq (fun i q =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).leaf (t i) q))
    intro q
    rcases q with _|(_|_) <;>
      first | exact g | exact r | exact PT.const hy.input (ratField 0) | exact PT.const hy.input (ratField 1)
  · intro κ ix y t q a hy ht hq ha
    have g := hv ix y t hy ht
    have r := (hu ix y t hy ht).mulRat g
    apply selectSlice hq (fun i q =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).unary (t i) q (a i)))
    intro q
    apply selectSlice ha (fun i a =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).unary (t i) q a))
    intro a
    rcases q with _|(_|_) <;> rcases a with _|(_|_) <;>
      first | exact g | exact r | exact PT.const hy.input (ratField 0) | exact PT.const hy.input (ratField 1)
  · intro κ ix y t q a b hy ht hq ha hb
    have g := hv ix y t hy ht
    have r := (hu ix y t hy ht).mulRat g
    apply selectSlice hq (fun i q =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).split (t i) q (a i) (b i)))
    intro q
    apply selectSlice ha (fun i a =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).split (t i) q a (b i)))
    intro a
    apply selectSlice hb (fun i b =>
      ratField ((Automaton.slice (u (ix i)) (v (ix i))).split (t i) q a b))
    intro b
    rcases q with _|(_|_) <;> rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
      first | exact g | exact r | exact PT.const hy.input (ratField 0) | exact PT.const hy.input (ratField 1)

end IntervalSums.Machine.Single
