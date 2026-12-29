/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldField

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite table of sites and the tests on both turns -/
namespace IntervalSums.Machine.Yield
open Signed.Gram TurnRead.Physical.Direct Listing ReaderData Single Words.Dimensions

def pattern (n H m : ℕ) :
    (Fin (H+1) × Option Bool × Fin (Full.cap m) × Span n × Span n) ≃ Site n H m where
  toFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1.1,s.2.2.2.1.2,s.2.2.2.2.1,s.2.2.2.2.2⟩
  invFun G := (G.h,G.dir,G.d,(G.lo,G.hi),G.left,G.right)
  left_inv _ := rfl
  right_inv _ := rfl

def sites (n H m : ℕ) : Listing (Site n H m) :=
  ((fins (H+1) (Nat.succ_pos _)).prod (bits.option.prod
    ((fins (Full.cap m) (by unfold Full.cap; omega)).prod ((spans n).prod (spans n))))).rename
    (pattern n H m)

def site {n H m : ℕ} (G : Site n H m) :=
  Frame.encode (ticks G.h.val) (Frame.encode (choice G.dir)
    (Frame.encode (ticks G.d.val) (Frame.encode (span (G.lo,G.hi)) (span (G.left,G.right)))))

theorem site_inj {n H m : ℕ} : Function.Injective (site (n:=n) (H:=H) (m:=m)) :=
  (sites n H m).inj

variable {ι : Type} {R n H m : ι → ℕ} {x : ι → Tape}
    {G : (i : ι) → Site (n i) (H i) (m i)} {u : (i : ι) → Fin (2^Full.cap (m i))}

theorem sites_pt (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => table site (sites (n i) (H i) (m i)).input.data) := by
  have f := (succ hn).finRows
  have a := (succ hH).finRows
  have s := f.depProduct f
  have b : PT R x (fun _ => table bits.option.code bits.option.input.data) := PT.const hn.input _
  have g : PT R x (fun i => (sites (n i) (H i) (m i)).tape) := by
    unfold sites
    simp only [rename_tape]
    exact a.depProduct (b.depProduct ((Catalog.cap_pt hm).finRows.depProduct (s.depProduct s)))
  exact g

theorem source_pt (hg : PT R x (fun i => site (G i))) (hu : PT R x (fun i => field (u i).val)) :
    PT R x (fun i => [decide (Incidence.source (G i) (u i))]) := by
  unfold site choice at hg
  have hd := hg.right.right.left
  apply hg.right.left.byOption
  · intro κ ix he
    exact ((hd.countNat.decNatEq (m := fun _ => 0) (PT.const hg.input _)).pull ix).eq
      fun i => by simp [Incidence.source,he]
  · intro κ ix a he ha
    have test b := ((hu.modNat hd.powTwo).decNatEq (residue_pt (!b) hd)).pull ix
    exact (ha.ite (test true) (test false)).eq fun i => by
      cases h : a i <;> simp [Incidence.source,he,h]

theorem target_pt (hH : PT R x (fun i => ticks (H i))) (hm : PT R x (fun i => ticks (m i)))
    (hg : PT R x (fun i => site (G i))) (hu : PT R x (fun i => field (u i).val)) :
    PT R x (fun i => [decide (Incidence.target (G i) (u i))]) := by
  unfold site choice at hg
  have hd := hg.right.right.left
  apply hg.right.left.byOption
  · intro κ ix he
    exact (PT.const (hg.input.pull ix) [true]).eq fun i => by simp [Incidence.target,he]
  · intro κ ix a he ha
    have test b := (((Catalog.half_pt hd).countNat.ltNat hm.countNat).decAnd
      (PT.shiftRecord b hH.countNat hg.left.countNat (Catalog.cap_pt hm).countNat hu hd)).pull ix
    exact (ha.ite (test true) (test false)).eq fun i => by
      cases h : a i <;> simp [Incidence.target,he,h]

end IntervalSums.Machine.Yield
