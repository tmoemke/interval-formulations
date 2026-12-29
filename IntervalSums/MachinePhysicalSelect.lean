/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalKey
public import IntervalSums.MachineDistinctRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Restricting and decoding finite lists -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Enumerate (Input)

def select {A : Type} (l : Input A) (p : A → Prop) : Input {x // p x} where
  data := (l.data.filter (fun v => ScalePT.bit (p v))).attachWith p
    (by intro a ha; exact (ScalePT.bit_true _).mp (List.mem_filter.mp ha).2)
  nodup := by
    apply List.Nodup.of_map (fun v => id v.val)
    rw [List.attachWith_map_val,List.map_id]
    exact l.nodup.filter _
  complete := by
    intro v
    rw [List.mem_attachWith,List.mem_filter]
    exact ⟨l.complete _,(ScalePT.bit_true _).mpr v.property⟩

def image {A B : Type} (l : List A) (d : A → Option B)
    (hd : ∀ b, ∃ a ∈ l, d a = some b) : Input B where
  data := (l.filterMap d).dedup
  nodup := List.nodup_dedup _
  complete := fun b => List.mem_dedup.mpr (List.mem_filterMap.mpr (hd b))

variable {ι : Type} {R : ι → ℕ} {x : ι → Machine.Tape} {A B : ι → Type} {e : (i : ι) → A i → Machine.Tape}
    {l : (i : ι) → Input (A i)} {p : (i : ι) → A i → Prop}

theorem select_pt (h : PT R x (fun i => table (e i) (l i).data))
    (test : ∀ {κ : Type} (ix : κ → ι) (v : (k : κ) → A (ix k)) (y : κ → Machine.Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => e (ix k) (v k)) →
      TestsPT (R ∘ ix) y (fun k => p (ix k) (v k))) :
    PT R x (fun i => table (fun v => e i v.val) (select (l i) (p i)).data) := by
  let L := fun i => (l i).data
  have ht := test (fun j : StepIndex L => j.1) (record L) _
    h.localInput.right h.localInput.left
  exact (h.filterRows (fun i v => ScalePT.bit (p i v)) ht).eq (fun i => by
    simp only [select,table,List.attachWith_map_val])

theorem image_pt {L : (i : ι) → List (A i)} {d : (i : ι) → A i → Option (B i)}
    {f : (i : ι) → B i → Machine.Tape} {hd : ∀ i b, ∃ a ∈ L i, d i a = some b}
    (h : PT R x (fun i => table (e i) (L i))) (hf : ∀ i, Function.Injective (f i))
    (body : ∀ {κ : Type} (ix : κ → ι) (v : (k : κ) → A (ix k)) (y : κ → Machine.Tape),
      (∀ k, v k ∈ L (ix k)) → PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun k => e (ix k) (v k)) →
      PT (R ∘ ix) y (fun k => table (f (ix k)) (d (ix k) (v k)).toList)) :
    PT R x (fun i => table (f i) (image (L i) (d i) (hd i)).data) :=
  (h.filterMapRows (f := f) d (body (fun j : StepIndex L => j.1) (record L) _
    (record_mem L) h.localInput.right h.localInput.left)).dedupRows hf

end
end IntervalSums.Machine.Physical
