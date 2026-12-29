/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalMask
public import IntervalSums.MachineSingleActive
public import IntervalSums.MachineGramDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Locating the retained indices in pivot order -/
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

open Single Slice.Rational

theorem put_mask (hn : PT R x (fun i => ticks (n i)))
    (test : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → Fin (n (ix k))) (y : κ → Machine.Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => fin (j k)) →
      TestsPT (R ∘ ix) y (fun k => j k ∈ K (ix k))) :
    PT R x (fun i => mask (K i)) := by
  apply hn.writeVec
  intro κ ix t y hy ht
  exact (test ix t y hy ht).eq (by intro i; simp [ScalePT.bit])

variable {a : ι → ℕ} {u : (i : ι) → Finset (Fin (perfect (a i)).size)}
    {t : (i : ι) → (perfect (a i)).kept (u i)}

theorem kept_pt (ha : PT R x (fun i => ticks (a i)))
    (h : PT R x (fun i => mask (u i))) (hb : Bound R (fun i => 2^a i)) :
    PT R x (fun i => mask ((perfect (a i)).kept (u i))) := by
  have hn := perfect_pt ha hb
  apply put_mask hn
  intro κ ix r y hy hr
  have all := all_indices (hy.comp (hn.pull ix)) (hy.comp (h.pull ix))
    (fun i j => ¬(r i = j.val ∨ (perfect (a (ix i))).prior j.val (r i))) (by
      intro τ iy k z hz hk
      have hh := hz.comp (hr.pull iy)
      have eq := (hh.countNat.decNatEq hk.countNat).truth.iffBit
        (q := fun i => r (iy i) = (k i).val) (fun i => Fin.ext_iff.symm)
      exact bit_not (bit_or eq (Cursor.ancestor_pt (hz.comp ((hy.comp (ha.pull ix)).pull iy))
        hk hh ((hb.pull ix).pull iy))))
  apply (bit_not all).iffBit
  intro i
  simp [Anchor.Search.Requests.mem_kept,imp_iff_not_or]

theorem ordinal_pt (ha : PT R x (fun i => ticks (a i)))
    (h : PT R x (fun i => mask ((perfect (a i)).kept (u i))))
    (ht : PT R x (fun i => fin (t i).val)) (hb : Bound R (fun i => 2^a i)) :
    PT R x (fun i => ticks (Record.ordinal (u i) (t i))) := by
  simp only [Record.ordinal,retained_eq]
  have hn := perfect_pt ha hb
  apply card_pt hn
  apply put_mask hn
  intro κ ix r y hy hr
  have hh := hy.comp (ha.pull ix)
  have f := Cursor.order_pt hh hr (hb.pull ix)
  have g := Cursor.order_pt hh (hy.comp (ht.pull ix)) (hb.pull ix)
  exact ((mem_pt (hy.comp (h.pull ix)) hr).andBit
    (f.countNat.ltNat g.countNat).truth).iffBit (by simp)

theorem name_pt {D f : ι → ℕ}
    {v : (i : ι) → K i → LeafName (n i) (D i) (f i)} {k : (i : ι) → K i}
    (h : PT R x (fun i => names (K i) (v i))) (hk : PT R x (fun i => fin (k i).val)) :
    PT R x (fun i => leaf (v i (k i))) := by
  unfold names vec at h
  have a : PT R x (fun i => opt leaf (some (v i (k i)))) :=
    (h.ordPos hk).eq (by intro i; simp [(k i).property])
  exact Path.Project.strip a

end
end IntervalSums.Machine.Physical
