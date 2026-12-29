/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalUnpack
public import IntervalSums.MachineForestCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Assigning leaf paths by pivot order after the shape check -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a D d f s b U : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Slice.Rational.Cell}
open Single Slice.Rational Words.Dimensions Anchor
variable {u N : ι → ℕ} {l r : ι → Shape} {o : (i : ι) → Fin (u i) → Offset (D i)}
    {K : (i : ι) → Record.Key (a i)} {t : (i : ι) → (perfect (a i)).kept (K i)}
    {v : (i : ι) → Record.Names (a i) (D i) (f i) (K i)}
local notation "markedSet" => fun i => Anchor.Search.Requests.kept (perfect (a i)) (K i)


theorem fetch {p : ι → List (List Bool)}
    (hp : PT R x (fun i => table id (p i))) (hj : PT R x (fun i => ticks (u i)))
    (hle : ∀ i, u i < (p i).length) :
    PT R x (fun i => (p i)[u i]?.getD []) := by
  apply hp.nth (v := fun i => (p i)[u i]?.getD []) hj
  intro i
  simp [List.getElem?_eq_getElem (hle i)]

theorem paths_size {a s D : ℕ} {l r : Shape} (h : Shape.Valid a s D l r) :
    (forestPaths l r).length = s := by
  simp [forestPaths,Shape.paths_length,h.1]

theorem assign_pt (ha : PT R x (fun i => ticks (a i))) (hd : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hk : PT R x (fun i => mask ((markedSet) i)))
    (hl : PT R x (fun i => Forest.code (N i) (l i))) (hr : PT R x (fun i => Forest.code (N i) (r i)))
    (ho : PT R x (fun i => vec (fun _ => off) (o i)))
    (hu : ∀ i, ((markedSet) i).card ≤ u i) (hb : Bound R (fun i => 2^a i))
    (hv : ∀ i, Shape.Valid (a i) ((markedSet) i).card (D i) (l i) (r i)) :
    PT R x (fun i => names ((markedSet) i) (Record.assign (K i) (f i) (l i) (r i) (o i))) := by
  have hn := perfect_pt ha hb
  have hp := Forest.fork_paths hl.right.right.right hr.right.right.right
  apply hn.writeVec
  intro κ ix j y hy hj
  have hm := mem_pt (hy.comp (hk.pull ix)) hj
  apply hm.split
  · apply (PT.const (hy.input.pull Subtype.val) [false]).eq
    intro w
    have e := (ScalePT.bit_false _).mp w.property
    simp [e,opt]
  · let iy := fun w : {z // ScalePT.bit (j z ∈ (markedSet) (ix z)) = true} => w.val
    let iz := ix ∘ iy
    let z := fun w => (⟨j (iy w),(ScalePT.bit_true _).mp w.property⟩ : (markedSet) (iz w))
    have hj' : PT (R ∘ iz) (y ∘ iy) (fun w => fin (z w).val) := hj.pull iy
    have he := hy.pull iy
    have ht := he.comp (ha.pull iz)
    have hm' := he.comp (hk.pull iz)
    have hg := ordinal_pt (t := z) ht hm' hj' (hb.pull iz)
    have hq := fetch (he.comp (hp.pull iz)) hg (by
      intro w
      rw [paths_size (hv (iz w))]
      exact Record.ordinal_lt _ _)
    let ord := fun w => (⟨_,(Record.ordinal_lt _ (z w)).trans_le (hu (iz w))⟩ : Fin (u (iz w)))
    unfold vec at ho
    have hw := (he.comp (ho.pull iz)).ordPos (j := ord) hg
    have hs := Cursor.order_pt ht hj' (hb.pull iz)
    have hh := unpack_pt (he.comp (hn.pull iz)) (he.comp (hd.pull iz))
      (he.comp (hf.pull iz)) hs hq hw
    apply ((PT.const hh.input [true]).append hh).eq
    intro w
    have e := (z w).property
    have e' := (ord w).isLt
    dsimp only [ord] at e'
    simp only [Function.comp_apply,iy,iz,z] at e e' ⊢
    rw [dif_pos e]
    simp only [Record.assign,dif_pos e',opt]
    rfl

end
end IntervalSums.Machine.Physical
