/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldCharge
public import IntervalSums.MachineLPTensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Listing the larger tags used by the compressed branch -/
namespace IntervalSums.Machine.Yield
open TurnRead.Physical.Direct Listing ReaderData Catalog Words.Dimensions Single
noncomputable section

def patterns := twice bits.option

def buckets (m : ℕ) := Factor.order patterns.input (fun _ => finOrder (2^m))

def maps (n H m : ℕ) := twice (twice (sites n H m).option)

def expanded (n H m : ℕ) : Enumerate.Input (PairTag n H m) :=
  prodOrder (tags n m).input (prodOrder (maps n H m).input (buckets m))

def named {n H m : ℕ} (τ : PairTag n H m) :=
  Frame.encode (name τ.1) (Frame.encode (pair (pair (opt site)) τ.2.1)
    (Factor.key patterns.input (fun _ => fin) τ.2.2))

theorem named_inj {n H m : ℕ} : Function.Injective (named (n:=n) (H:=H) (m:=m)) :=
  pair_inj (tags n m).inj (pair_inj (maps n H m).inj
    (Factor.key_inj patterns.input (g := fun _ => fin (n := 2^m)) (fun _ => fin_inj)))

variable {ι : Type} {R n H m : ι → ℕ} {x : ι → Tape}

theorem generateTwice {A : ι → Type} {l : (i : ι) → Listing (A i)}
    (h : PT R x (fun i => (l i).tape)) :
    PT R x (fun i => (twice (l i)).tape) := by
  unfold twice
  simp only [rename_tape]
  unfold tape at h
  exact h.depProduct h

theorem maps_pt (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => table (maps (n i) (H i) (m i)).code (maps (n i) (H i) (m i)).input.data) := by
  have g : PT R x (fun i => (sites (n i) (H i) (m i)).option.tape) :=
    (sites_pt hn hH hm).optionRows
  exact generateTwice (generateTwice g)

theorem buckets_pt (hm : PT R x (fun i => ticks (m i))) (hb : Bound R (fun i => 2^m i)) :
    PT R x (fun i => table (Factor.key patterns.input (fun _ => fin)) (buckets (m i)).data) := by
  have l : PT R x (fun _ => table patterns.code patterns.input.data) := PT.const hm.input _
  have f := (hm.powTwo.ticksNat hb).finRows
  have h := l.tabulate (fun i _ => table fin (finOrder (2^m i)).data)
    (l.localInput.right.comp (f.pull (fun j : StepIndex (fun _ : ι => patterns.input.data) => j.1)))
  exact PT.functionRows (l := fun _ => patterns.input) (g := fun _ _ => fin)
    (q := fun i _ => finOrder (2^m i)) h
    ((hb.pow (Fintype.card (Bool → Option Bool))).mono (by intro i; simp))

theorem expanded_pt (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hb : Bound R (fun i => 2^m i)) :
    PT R x (fun i => table named (expanded (n i) (H i) (m i)).data) :=
  (generate hn hm hb).depProduct ((maps_pt hn hH hm).depProduct (buckets_pt hm hb))

theorem value_pt {τ : (i : ι) → PairTag (n i) (H i) (m i)} {s : ι → Bool → Option Bool}
    (ht : PT R x (fun i => named (τ i))) (hs : PT R x (fun i => patterns.code (s i))) :
    PT R x (fun i => ticks ((τ i).2.2 (s i)).val) := by
  have a : PT R x (fun _ => table patterns.code patterns.input.data) := PT.const hs.input _
  have j := a.number hs (fun _ => patterns.inj)
  unfold named Factor.key at ht
  exact ht.right.right.nth j (v := s) (fun i => List.getElem?_idxOf (patterns.input.complete _))

end
end IntervalSums.Machine.Yield
