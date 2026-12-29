/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Reusing a local family when a new coordinate has been read -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable {V : (i : ι) → Q i → Type}
    {B : (i : ι) → ∀ j, Automaton (T i) (V i j)}

theorem Family.pull {κ : Type} (h : Family R x e f B) (ix : κ → ι) :
    Family (R ∘ ix) (x ∘ ix) (fun i => e (ix i)) (fun i => f (ix i)) (fun i => B (ix i)) :=
  Prepared.pull h (fun j : Sigma (fun i => Q (ix i)) => ⟨ix j.1,j.2⟩)

theorem Family.comp (h : Family R x e f B) (g : PT R y x) :
    Family R y e f B := by
  let ix := fun j : Sigma Q => j.1
  obtain ⟨q,a,hq⟩ := h
  have b := PT.id (Short.pair (x := fun j : Sigma Q => f j.1 j.2)
    (show Short (R ∘ ix) (fun j : Sigma Q => f j.1 j.2) from
      hq.states.input.mono (fun j => by rw [Frame.length_encode]; dsimp only; omega))
    (g.input.pull ix))
  exact ⟨q,a,hq.comp (b.left.pair (b.right.comp (g.pull ix)))⟩
end IntervalSums.Machine.Single
