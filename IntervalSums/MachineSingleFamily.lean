/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Numbering the states of an entire family of readers

Given a table of keys, each local automaton can run its own state
enumeration. The surrounding compiler attaches the coordinate number
and computes exactly the table requested by the Gram machine.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}
    {T J : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → J i → Tape} {Q : (i : ι) → J i → Type}
    {A : (i : ι) → ∀ j, Automaton (T i) (Q i j)}

def Family (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (f : (i : ι) → J i → Tape) (A : (i : ι) → ∀ j, Automaton (T i) (Q i j)) :=
  Prepared (fun z : Sigma J => R z.1) (fun z => Frame.encode (f z.1 z.2) (x z.1))
    (fun z => e z.1) (fun z => A z.1 z.2)

theorem Family.atKey {κ : Type} {y : κ → Tape} (h : Family R x e f A)
    (ix : κ → ι) (k : (i : κ) → J (ix i))
    (hy : PT (R ∘ ix) y (x ∘ ix)) (hk : PT (R ∘ ix) y (fun i => f (ix i) (k i))) :
    Prepared (R ∘ ix) y (fun i => e (ix i)) (fun i => A (ix i) (k i)) :=
  (Prepared.pull h (fun i => ⟨ix i,k i⟩)).comp (hk.pair hy)

variable {C D : ι → Type} [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    [∀ i, DecidableEq (T i)] {ts : (i : ι) → Input (T i)}
    {ks : (i : ι) → Input (Signed.Fields (C i) (D i))}
    {g : (i : ι) → Signed.Fields (C i) (D i) → Tape}
    {U : (i : ι) → Signed.Fields (C i) (D i) → Type}
    [∀ i j, DecidableEq (U i j)]
    {B : (i : ι) → ∀ j, Automaton (T i) (U i j)}

theorem readers_pt (h : Family R x e g B)
    (ht : PT R x (fun i => table (e i) (ts i).data)) (he : ∀ i, Function.Injective (e i))
    (hk : PT R x (fun i => table (g i) (ks i).data)) (hg : ∀ i, Function.Injective (g i)) :
    ∃ qs : (i : ι) → ∀ j, Input (U i j),
      PT R x (fun i => table reader ((ks i).data.map (toReader (B i) (ts i) (qs i) (ks i)))) := by
  obtain ⟨q,f,hq⟩ := h
  let qs := fun (i : ι) (j : Signed.Fields (C i) (D i)) => q ⟨i,j⟩
  let l := fun i => (ks i).data
  let ix := fun j : StepIndex l => j.1
  have z := hk.localInput
  have id := (z.right.comp (hk.pull ix)).number z.left (fun j => hg (ix j))
  have a := hq.pull (fun j : StepIndex l => ⟨ix j,record l j⟩)
  have b := a.reader id (z.right.comp (ht.pull ix)) (fun j => he (ix j))
  exact ⟨qs,hk.mapRows (f := fun _ => reader)
    (fun i => toReader (B i) (ts i) (qs i) (ks i)) b⟩

end IntervalSums.Machine.Single
