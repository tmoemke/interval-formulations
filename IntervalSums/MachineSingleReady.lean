/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSum
public import IntervalSums.MachineSinglePull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Dispatch by a key when the state type depends on the test -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

abbrev Ready (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (D : (i : ι) → Signed.Gram.Test (T i)) :=
  Prepared R x e (fun i => (D i).read)

variable {j : (i : ι) → T i ⊕ Q i}
variable {V U : ι → Type} {t : (i : ι) → V i → Tape}
    {B : (i : ι) → Signed.Gram.Test (V i)}

theorem Ready.bySum (h : PT R x (fun i => sumKey (e i) (f i) (j i)))
    (h0 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → T (ix i)),
      (∀ i, j (ix i) = .inl (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => e (ix i) (v i)) →
      Ready (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i)))
    (h1 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → Q (ix i)),
      (∀ i, j (ix i) = .inr (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => f (ix i) (v i)) →
      Ready (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i))) :
    Ready R x t B := by
  exact Prepared.bySum h h0 h1

theorem Ready.byOption {o : (i : ι) → Option (Q i)}
    (h : PT R x (fun i => Catalog.opt (f i) (o i)))
    (hn : ∀ {κ : Type} (ix : κ → ι), (∀ i, o (ix i) = none) →
      Ready (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i)))
    (hs : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → Q (ix i)),
      (∀ i, o (ix i) = some (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => f (ix i) (v i)) →
      Ready (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i))) :
    Ready R x t B := by
  exact Prepared.byOption h hn hs

end IntervalSums.Machine.Single
