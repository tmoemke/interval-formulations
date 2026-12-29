/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleGuess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Tables and projections for subdivision guesses -/
namespace IntervalSums.Machine.Single.Guess
open Enumerate (Input)
open ReaderData Catalog Listing Anchor.Subdivision.Slice
open Words.Dimensions

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n f : ι → ℕ} {x : ι → Tape}

theorem digits_pt (hn : PT R x (fun i => ticks (n i)))
    (hb : Bound R (fun i => 2^n i)) :
    PT R x (fun i => table (digits (n i)) (bits.power (n i)).input.data) := by
  refine Catalog.tabPi (fun _ _ => bits.values) (fun _ _ => bits.code) hn
    (fun i => (bits.power (n i)).pos) ?_ (fun h _ => PT.const h.input bits.tape)
  change Bound R (fun i => (bits.power (n i)).count)
  exact hb.mono (by intro i; simp [Listing.count_eq])

theorem paths_pt (hf : PT R x (fun i => ticks (f i)))
    (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table (route (f i)) (wayOrder (f i)).data) := by
  let l := fun i => List.finRange (f i+2)
  let ix := fun j : StepIndex l => j.1
  let k := record l
  have h := (tick_add hf (b := fun _ => 2) (PT.const hf.input _)).finRows
  have hk : PT (R ∘ ix) (fun j => Frame.encode (fin (k j)) (x j.1))
      (fun j => ticks (k j).val) := h.localInput.left
  have d := digits_pt hk ((hb.pull ix).mono (fun j => Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ (k j).isLt)))
  have z := d.localInput
  have a := d.mapRows (B := fun j => Way (f (ix j))) (f := fun j => route (f (ix j)))
    (fun j v => ⟨k j,v⟩) (z.right.left.pair z.left)
  exact h.bindRows (f := fun i => route (f i)) (fun _ j =>
    (bits.power j.val).input.data.map (Sigma.mk j)) a

theorem choices_pt (hn : PT R x (fun i => ticks (n i)))
    (hf : PT R x (fun i => ticks (f i))) (hb : Bound R (fun i => 2^n i))
    (hc : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table (key (n i) (f i)) (choices (n i) (f i)).data) := by
  have b := digits_pt hn hb
  exact ((paths_pt hf hc).depProduct (b.depProduct b)).eq (fun i => (tape _ _).symm)

variable {a : (i : ι) → Bits (n i)} {s : ι → Finset ℕ}
    {j : ι → ℕ} {w : (i : ι) → OptionAt (n i) (f i)}

theorem route_pt (hw : PT R x (fun i => key (n i) (f i) (w i))) :
    PT R x (fun i => table (fun b => [b]) (w i).val.1) := by
  unfold key seq pairKey route sigmaKey at hw
  exact hw.left.right.eq (by
    intro i
    change vec (fun _ b => [b]) (w i).val.1.get = _
    refine Eq.trans ?_ (congrArg (table (fun b => [b])) (List.ofFn_get (w i).val.1))
    simp only [List.ofFn_eq_map,Catalog.vec,table,List.map_map,Function.comp_def])

theorem member_pt (hs : PT R x (fun i => digits (n i) (mask (s i))))
    (hj : PT R x (fun i => ticks (j i))) (hl : ∀ i, j i < n i) :
    PT R x (fun i => [decide (j i ∈ s i)]) := by
  change PT R x (fun i => table (fun l : Fin (n i) => [mask (s i) l])
    (List.finRange _)) at hs
  exact hs.nth (v := fun i => ⟨j i,hl i⟩) hj (by
    intro i
    rw [List.getElem?_eq_getElem (by simpa using hl i)]
    simp)

theorem mask_length (s : Finset ℕ) {n : ℕ} (h : s ⊆ Finset.range n) :
    ((List.finRange n).filter (mask s)).length = s.card := by
  let l := (List.finRange n).filter (mask s)
  have he : l.toFinset.image Fin.val = s := by
    refine Eq.trans ?_ (marked_mask h)
    unfold marked
    congr 1
    ext j
    simp [l]
  have hd : l.Nodup := (List.nodup_finRange _).filter _
  change l.length = s.card
  rw [← he,Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup hd]

theorem card_pt (hs : PT R x (fun i => digits (n i) (mask (s i))))
    (hl : ∀ i, s i ⊆ Finset.range (n i)) :
    PT R x (fun i => ticks (s i).card) := by
  change PT R x (fun i => table (fun l : Fin (n i) => [mask (s i) l])
    (List.finRange _)) at hs
  exact (hs.filterRows (fun i => mask (s i)) hs.localInput.left).size.eq
    (fun i => congrArg ticks (mask_length _ (hl i)))

end IntervalSums.Machine.Single.Guess
