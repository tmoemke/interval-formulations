/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalSelect
public import IntervalSums.MachineCursorMachine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating possible sets of requested pivots -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Enumerate (Input)
variable {ι : Type} {R n s : ι → ℕ} {x : ι → Machine.Tape} {K : (i : ι) → Finset (Fin (n i))}
    {j : (i : ι) → Fin (n i)}

def indices {n : ℕ} (K : Finset (Fin n)) : Input K :=
  select ⟨List.finRange n,List.nodup_finRange _,by simp⟩ (· ∈ K)

theorem mem_pt (h : PT R x (fun i => mask (K i))) (hj : PT R x (fun i => fin (j i))) :
    TestsPT R x (fun i => j i ∈ K i) := by
  unfold mask vec at h
  exact (h.ordPos hj).truth

theorem indices_pt (hn : PT R x (fun i => ticks (n i))) (h : PT R x (fun i => mask (K i))) :
    PT R x (fun i => table (fun j => fin j.val) (indices (K i)).data) := by
  unfold indices
  apply select_pt hn.finRows
  exact fun ix j y hy hj => mem_pt (hy.comp (h.pull ix)) hj

theorem card_pt (hn : PT R x (fun i => ticks (n i))) (h : PT R x (fun i => mask (K i))) :
    PT R x (fun i => ticks (K i).card) := by
  have r := indices_pt hn h
  unfold table at r
  exact r.length.eq (by
    intro i
    rw [List.length_map,GramDot.length_order,Fintype.card_coe])

theorem all_indices (hn : PT R x (fun i => ticks (n i))) (h : PT R x (fun i => mask (K i)))
    (p : (i : ι) → K i → Prop)
    (test : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → K (ix k)) (y : κ → Machine.Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => fin (j k).val) →
      TestsPT (R ∘ ix) y (fun k => p (ix k) (j k))) :
    TestsPT R x (fun i => ∀ j, p i j) := by
  have v := indices_pt hn h
  let L := fun i => (indices (K i)).data
  apply (v.everyRows p (test (fun j : StepIndex L => j.1) (record L) _
    v.localInput.right v.localInput.left)).iffBit
  exact fun i => ⟨fun g j => g _ ((indices (K i)).complete _),fun g j _ => g j⟩

def subsets (n : ℕ) : Listing (Finset (Fin n)) :=
  (Listing.bits.power n).rename ⟨fun f => Finset.univ.filter (fun j => f j),
    fun K j => decide (j ∈ K),by intro f; funext j; simp, by intro K; ext j; simp⟩

def keys (n s : ℕ) : Input (Enumerate.Keys.Key n s) :=
  select (subsets n).input (fun K => K.card ≤ s)

theorem subsets_pt (hn : PT R x (fun i => ticks (n i))) (hb : Bound R (fun i => 2^n i)) :
    PT R x (fun i => table mask (subsets (n i)).input.data) := by
  have v : Listing.Generates R x (fun i => Listing.bits.power (n i)) :=
    Listing.Generates.pi hn (fun _ _ _ hy _ => Listing.Generates.fixed hy.input _)
  have w : Listing.Generates R x (fun i => subsets (n i)) := v.rename _
  exact w.build (hb.mono (by intro i; simp [Listing.count_eq]))

theorem keys_pt (hn : PT R x (fun i => ticks (n i))) (hs : PT R x (fun i => ticks (s i)))
    (hb : Bound R (fun i => 2^n i)) :
    PT R x (fun i => table (fun j => mask j.val) (keys (n i) (s i)).data) := by
  unfold keys
  apply select_pt (subsets_pt hn hb)
  intro κ ix v y hy hv
  exact ((card_pt (hy.comp (hn.pull ix)) hv).countNat.decNatLe
    (hy.comp (hs.pull ix)).countNat).truth

end
end IntervalSums.Machine.Physical
