/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPNumber
public import IntervalSums.MachineOrdCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local coefficients of individual readers

A local procedure enumerates the state names and computes any one
transition or final coefficient. It is independent of the numbering
assigned to the states in the full coordinate list.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

structure Fixed (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (A : (i : ι) → Automaton (T i) (Q i)) (qs : (i : ι) → Input (Q i))
    (f : (i : ι) → Q i → Tape) : Prop where
  inj : ∀ i, Function.Injective (f i)
  states : PT R x (fun i => table (f i) (qs i).data)
  final : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (q : (i : κ) → Q (ix i)),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => f (ix i) (q i)) →
    PT (R ∘ ix) y (fun i => ratField ((A (ix i)).final (q i)))
  leaf : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (t : (i : κ) → T (ix i)) (q : (i : κ) → Q (ix i)),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => e (ix i) (t i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (q i)) →
    PT (R ∘ ix) y (fun i => ratField ((A (ix i)).leaf (t i) (q i)))
  unary : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (t : (i : κ) → T (ix i)) (q a : (i : κ) → Q (ix i)),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => e (ix i) (t i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (q i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (a i)) →
    PT (R ∘ ix) y (fun i => ratField ((A (ix i)).unary (t i) (q i) (a i)))
  split : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (t : (i : κ) → T (ix i)) (q a b : (i : κ) → Q (ix i)),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => e (ix i) (t i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (q i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (a i)) →
    PT (R ∘ ix) y (fun i => f (ix i) (b i)) →
    PT (R ∘ ix) y (fun i => ratField ((A (ix i)).split (t i) (q i) (a i) (b i)))

def Prepared (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (A : (i : ι) → Automaton (T i) (Q i)) : Prop :=
  ∃ qs f, Fixed R x e A qs f

theorem Fixed.pull {κ : Type} (h : Fixed R x e A qs f) (j : κ → ι) :
    Fixed (R ∘ j) (x ∘ j) (fun i => e (j i)) (fun i => A (j i))
      (fun i => qs (j i)) (fun i => f (j i)) where
  inj i := h.inj (j i)
  states := h.states.pull j
  final ix := h.final (j ∘ ix)
  leaf ix := h.leaf (j ∘ ix)
  unary ix := h.unary (j ∘ ix)
  split ix := h.split (j ∘ ix)

theorem Fixed.comp (h : Fixed R x e A qs f) (g : PT R y x) : Fixed R y e A qs f where
  inj := h.inj
  states := g.comp h.states
  final ix z q hz := h.final ix z q (hz.comp (g.pull ix))
  leaf ix z t q hz := h.leaf ix z t q (hz.comp (g.pull ix))
  unary ix z t q a hz := h.unary ix z t q a (hz.comp (g.pull ix))
  split ix z t q a b hz := h.split ix z t q a b (hz.comp (g.pull ix))

theorem Prepared.pull {κ : Type} (h : Prepared R x e A) (j : κ → ι) :
    Prepared (R ∘ j) (x ∘ j) (fun i => e (j i)) (fun i => A (j i)) := by
  obtain ⟨_,_,a⟩ := h
  exact ⟨_,_,a.pull j⟩

theorem Prepared.comp (h : Prepared R x e A) (g : PT R y x) :
    Prepared R y e A := by
  obtain ⟨_,_,a⟩ := h
  exact ⟨_,_,a.comp g⟩

end IntervalSums.Machine.Single
