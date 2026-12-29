/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalAssign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Testing path equality, interval membership and disjointness -/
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


theorem valid_pt (ha : PT R x (fun i => ticks (a i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hk : PT R x (fun i => mask ((markedSet) i)))
    (hl : PT R x (fun i => Forest.code (N i) (l i))) (hr : PT R x (fun i => Forest.code (N i) (r i)))
    (he : PT R x (fun i => names ((markedSet) i) (v i)))
    (hb : Bound R (fun i => 2^a i)) (hw : Bound R (fun i => 2^(f i+1)))
    (hv : ∀ i, Shape.Valid (a i) ((markedSet) i).card (D i) (l i) (r i)) :
    TestsPT R x (fun i => Record.valid (c i) (K i) (d i) (l i) (r i) (v i)) := by
  have hn := perfect_pt ha hb
  have hp := Forest.fork_paths hl.right.right.right hr.right.right.right
  have h₁ := all_indices hn hk (fun i j =>
    (forestPaths (l i) (r i))[Record.ordinal (K i) j]? = some (v i j).path) (by
      intro κ ix t y hy ht
      have hh := hy.comp (ha.pull ix)
      have hh' := hy.comp (hk.pull ix)
      have hq := ordinal_pt (t := t) hh hh' ht (hb.pull ix)
      have hl (k : κ) : Record.ordinal (K (ix k)) (t k) <
          (forestPaths (l (ix k)) (r (ix k))).length := by
        rw [paths_size (hv _)]
        exact Record.ordinal_lt _ _
      have u := fetch (hy.comp (hp.pull ix)) hq hl
      have w := name_pt (k := t) (hy.comp (he.pull ix)) ht
      apply (u.same w.left).decideBit.truth.iffBit
      intro k
      simp [List.getElem?_eq_getElem (hl k)])
  have h₂ := all_indices hn hk (fun i j =>
    (v i j).first ≤ (perfect (a i)).orderAt 0 j.val ∧
      (perfect (a i)).orderAt 0 j.val < (v i j).first + (v i j).n) (by
      intro κ ix t y hy ht
      have u := name_pt (k := t) (hy.comp (he.pull ix)) ht
      have z := Cursor.order_pt (hy.comp (ha.pull ix)) ht (hb.pull ix)
      exact (u.right.left.countNat.decNatLe z.countNat).truth.andBit
        (z.countNat.ltNat (tick_add u.right.left u.right.right.left).countNat).truth)
  have h₃ := all_indices hn hk (fun i j => ∀ k, Record.compatible (d i) (c i) (v i j) (v i k)) (by
    intro κ ix t y hy ht
    have hu := hy.comp (he.pull ix)
    have u := name_pt (k := t) hu ht
    apply all_indices (hy.comp (hn.pull ix)) (hy.comp (hk.pull ix))
    intro τ iy k z hz hk'
    have g := hz.comp (hy.pull iy)
    exact compatible_pt (g.comp (hd.pull (ix ∘ iy))) (g.comp (hf.pull (ix ∘ iy)))
      (g.comp (hc.pull (ix ∘ iy))) (hz.comp (u.pull iy))
      (name_pt (k := k) (hz.comp (hu.pull iy)) hk') ((hw.pull ix).pull iy))
  apply (h₁.andBit (h₂.andBit h₃)).iffBit
  intro i
  simp only [Record.valid,retained_eq,hv i,true_and,Record.matchesList]

end
end IntervalSums.Machine.Physical
