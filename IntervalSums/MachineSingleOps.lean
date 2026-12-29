/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleTotal
public import IntervalSums.MachineSinglePlus

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Local closure of the rational test operations -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

open Signed.Gram
variable {a b : (i : ι) → Test (T i)}

theorem Ready.pull {κ : Type} (h : Ready R x e a) (ix : κ → ι) :
    Ready (R ∘ ix) (x ∘ ix) (fun i => e (ix i)) (fun i => a (ix i)) :=
  Prepared.pull h ix

theorem Ready.comp (h : Ready R x e a) (g : PT R y x) : Ready R y e a :=
  Prepared.comp h g

theorem Ready.both (h : Ready R x e a) (g : Ready R x e b) :
    Ready R x e (fun i => (a i).both (b i)) :=
  Prepared.tensor h g

theorem Ready.times {r : ι → ℚ} (h : Ready R x e a)
    (g : PT R x (fun i => ratField (r i))) :
    Ready R x e (fun i => (a i).times (r i)) :=
  Prepared.scale h g

theorem Ready.short (h : Ready R x e a) : Short R x := by
  obtain ⟨_,_,u⟩ := h
  exact u.states.input

theorem Ready.minus (h : Ready R x e a) :
    Ready R x e (fun i => (a i).minus) :=
  Prepared.plus (Prepared.constant (c := fun _ => 1) (PT.const h.short _))
    (Prepared.scale h (r := fun _ => -1) (PT.const h.short _))

theorem Ready.fixed {r : ι → ℚ} (h : PT R x (fun i => ratField (r i))) :
    Ready R x e (fun i => Test.fixed (r i)) :=
  Prepared.constant h

theorem Family.intro {V : (i : ι) → Q i → Type} {B : (i : ι) → ∀ j, Automaton (T i) (V i j)}
    (h : PT R x (fun i => table (f i) (qs i).data))
    (localTest : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → Q (ix i)),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => f (ix i) (j i)) →
      Prepared (R ∘ ix) y (fun i => e (ix i)) (fun i => B (ix i) (j i))) :
    Family R x e f B := by
  let ix := fun z : Sigma Q => z.1
  have hk : Short (R ∘ ix) (fun z => f (ix z) z.2) :=
    (h.output.pull ix).mono (fun z => entry_length _ ((qs (ix z)).complete z.2))
  have p := PT.id (hk.pair (h.input.pull ix))
  exact localTest ix _ (fun z => z.2) p.right p.left

theorem Ready.total [∀ i, DecidableEq (Q i)] [∀ i, Fintype (Q i)]
    {B : (i : ι) → Q i → Test (T i)}
    (h : PT R x (fun i => table (f i) (qs i).data)) (hf : ∀ i, Function.Injective (f i))
    (localTest : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → Q (ix i)),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => f (ix i) (j i)) →
      Ready (R ∘ ix) y (fun i => e (ix i)) (fun i => B (ix i) (j i))) :
    Ready R x e (fun i => Test.total (B i)) :=
  Prepared.sumOf (e := e) (A := fun i j => (B i j).read) h hf
    (Family.intro (B := fun i j => (B i j).read) h localTest)

end IntervalSums.Machine.Single
