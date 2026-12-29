/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineListing
public import IntervalSums.MachineSingleSigma
public import IntervalSums.MachineSingleSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating dependent columns from their factors -/
namespace IntervalSums.Machine
open Catalog Single ReaderData
open Enumerate (Input)
variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {A : ι → Type} {D : (i : ι) → A i → Type}

theorem PT.sigmaNames {l : (i : ι) → Input (A i)} {f : (i : ι) → A i → Tape}
    {q : (i : ι) → ∀ j, Input (D i j)} {g : (i : ι) → ∀ j, D i j → Tape}
    (h : PT R x (fun i => table (f i) (l i).data))
    (body : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → A (ix k)) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => f (ix k) (j k)) →
      PT (R ∘ ix) y (fun k => table (g (ix k) (j k)) (q (ix k) (j k)).data)) :
    PT R x (fun i => table (sigmaKey (f i) (g i)) (sigmaOrder (l i) (q i)).data) := by
  let a := fun i => (l i).data
  let ix := fun j : StepIndex a => j.1
  have st := body ix (record a) _ h.localInput.right h.localInput.left
  have z := st.localInput
  have r := st.mapRows (B := fun j => Sigma (D (ix j)))
    (f := fun j => sigmaKey (f (ix j)) (g (ix j)))
    (fun j v => ⟨record a j,v⟩) (z.right.left.pair z.left)
  exact h.bindRows (f := fun i => sigmaKey (f i) (g i))
    (fun i j => (q i j).data.map (Sigma.mk j)) r

theorem Listing.Generates.pi {F : (i : ι) → Fin (n i) → Type}
    {v : (i : ι) → ∀ j, Listing (F i j)}
    (h : PT R x (fun i => ticks (n i)))
    (body : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → Fin (n (ix k))) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => fin (j k)) →
      Generates (R ∘ ix) y (fun k => v (ix k) (j k))) :
    Generates R x (fun i => Listing.pi (v i)) := by
  intro hb
  refine pi_pt (fun i j => (v i j).values) (fun i j => (v i j).code) ?_
    (fun i => Listing.pi_pos (v i)) hb
  let ix := fun j : Axis n => j.1
  have z := h.finRows.localInput
  apply h.finRows.tabulate
  exact body ix (atAxis n) _ z.right z.left ((hb.pull ix).mono (fun j =>
    factor_le (fun a => (v (ix j) a).values) (Listing.pi_pos (v (ix j))) _))

end IntervalSums.Machine
