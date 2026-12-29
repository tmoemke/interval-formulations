/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating and accessing dependent products at a frame -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Single
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {j : (i : ι) → Source (m i)}
    {p : (i : ι) → LayerPlan (n i) (m i) (M i)}
    {q : (i : ι) → FramePlan (n i) (m i) (M i) 16}

variable {A : ι → Type} {B : (i : ι) → A i → Type} {l : (i : ι) → Input (A i)}
    {f : (i : ι) → A i → Tape} {g : (i : ι) → ∀ j, B i j → Tape}
    {r : (i : ι) → ∀ j, Input (B i j)}

theorem allRows [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i j, Fintype (B i j)]
    (h : PT R x (fun i => table (f i) (l i).data))
    (hb : Bound R (fun i => Nat.card (∀ j, B i j)))
    (body : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → A (ix i)),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => f (ix i) (j i)) →
      PT (R ∘ ix) y (fun i => table (g (ix i) (j i)) (r (ix i) (j i)).data)) :
    PT R x (fun i => table (Factor.key (l i) (g i)) (Factor.order (l i) (r i)).data) := by
  let L := fun i => (l i).data
  let ix := fun j : StepIndex L => j.1
  apply PT.functionRows
  · exact h.tabulate _ (body ix _ (record L) h.localInput.right h.localInput.left)
  exact hb.mono (by intro i; rw [Nat.card_eq_fintype_card])

theorem atIndex [∀ i, DecidableEq (A i)]
    {u : (i : ι) → ∀ j, B i j} {j : (i : ι) → A i}
    (h : PT R x (fun i => table (f i) (l i).data)) (hf : ∀ i, Function.Injective (f i))
    (hu : PT R x (fun i => Factor.key (l i) (g i) (u i)))
    (hj : PT R x (fun i => f i (j i))) :
    PT R x (fun i => g i (j i) (u i (j i))) := by
  unfold Factor.key at hu
  exact hu.nth (h.number hj hf) (v := j) (fun i => List.getElem?_idxOf ((l i).complete _))

theorem optional {A : ι → Type}
    {e : (i : ι) → A i → Tape} {l : (i : ι) → Input (A i)}
    (h : PT R x (fun i => table (e i) (l i).data)) :
    PT R x (fun i => table (Catalog.opt (e i)) (ReaderData.optOrder (l i)).data) := by
  have g := h.mapRows (f := fun i => Catalog.opt (e i)) (fun _ => some)
    ((PT.const h.localInput.input [true]).append h.localInput.left)
  exact (PT.const h.input [false]).pair g

end
end IntervalSums.Machine.GramLP
