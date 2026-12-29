/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSiteReader
public import IntervalSums.MachineSingleChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Charging the sites covering a specified endpoint -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {j : (i : ι) → I i × Bool} {level : (i : ι) → I i → ℕ}
    {endpt : (i : ι) → I i × Bool → ℕ} {T : ι → ℕ → ℕ → ℚ}

theorem used_pt (hl : PT R x (fun i => ticks (level i (j i).1)))
    (ha : PT R x (fun i => field (endpt i (j i))))
    (hg : PT R x (fun i => site (G i))) :
    PT R x (fun i => ratField (Incidence.used (level i) (endpt i) (G i) (j i))) := by
  unfold site Single.span pairKey Catalog.fin at hg
  have l := hg.right.right.right.left
  have r := hg.right.right.right.right
  have c := l.left.countNat.natRat
  have u := (succ l.right).countNat.natRat.subRat c
  have v := (succ r.right).countNat.natRat.subRat r.left.countNat.natRat
  have d := Cells.two_pt (u.maxRat v).ceilRat.tickClog
  have b := (c.divRat d).floorRat.natRat.mulRat d
  have twice := (PT.const hg.input (ratField 2)).mulRat d
  exact indicator_pt ((hg.left.countNat.decNatEq hl.countNat).decAnd
    ((b.floorRat.decNatLe ha).decAnd (ha.ltNat (b.addRat twice).floorRat)))

theorem dir_eq {a b : ι → Option Bool} (ha : PT R x (fun i => choice (a i)))
    (hb : PT R x (fun i => choice (b i))) :
    PT R x (fun i => [decide (a i = b i)]) :=
  (ha.same hb).eq fun i => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp [choice,(Catalog.opt_inj (e := flag) (by intro a b; simp [flag])).eq_iff]

theorem active_pt (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => field (M i)))
    (hl : PT R x (fun i => ticks (level i (j i).1)))
    (ha : PT R x (fun i => ticks (endpt i (j i)))) (hb : PT R x (fun i => [(j i).2]))
    (hg : PT R x (fun i => site (G i)))
    (ht : Coordinates R x (fun i => T i (G i).h.val)) :
    PT R x (fun i => [Incidence.activated (m i) (M i) (T i) (level i) (endpt i) (j i) (G i)]) := by
  unfold site at hg
  have hs := hg.right.right.right.left
  have hv := hg.right.right.right.right
  have f := ht.levels hs hv
  unfold Single.span pairKey Catalog.fin at hs
  have hc := ht.root hs.left f
  unfold Cells.code at hc
  have g := mesh_pt hm hM hg.right.right.left f
  have left := ((boundary_pt hc.left g (ht.read hs.left)).addRat g).leRat (ht.read (succ ha))
  have ok := left.decAnd ((ht.read ha).ltRat (boundary_pt hc.left g (ht.read (succ hs.right))))
  have some : PT R x (fun i => choice (some (j i).2)) := (PT.const hb.input [true]).append hb
  have d := hg.right.left
  have allowed := (dir_eq d (b := fun _ => none) (PT.const hb.input _)).decOr (dir_eq d some)
  have t := (hl.countNat.decNatEq hg.left.countNat).decAnd allowed
  exact (t.ite ok (PT.const hb.input [false])).eq (fun i => by
    unfold Incidence.activated
    split
    · rename_i h; rw [h];rfl
    · rename_i h; rw [Bool.not_eq_true _ |>.mp h];rfl)

end
end IntervalSums.Machine.Yield
