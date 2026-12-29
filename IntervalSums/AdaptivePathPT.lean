/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptivePath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling the path insertion. The loop bound is the tree height. -/
namespace IntervalSums.Adaptive
open Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

namespace Path.Cursor
variable {a : ι → Cursor}

theorem size_pt (h : PT R x (fun i => (a i).code)) : Bound R (fun i => (a i).size) := by
  have g := Cell.size_pt h.afterNat.afterNat.afterNat.afterNat.left
  apply (((h.output.scale 2).add (g.scale 2)).inc 3).mono
  intro i; simp only [code,size,List.length_append,Frame.length_encode]; omega

theorem step_pt (d : Bool) (h : PT R x (fun i => (a i).code)) :
    PT R x (fun i => ((a i).step d).code) := by
  have c := h.firstNat
  have z := h.afterNat.firstNat
  have u := h.afterNat.afterNat.firstNat
  have k := h.afterNat.afterNat.afterNat.firstNat
  have v := h.afterNat.afterNat.afterNat.afterNat
  have j := v.left
  have t := v.right.left
  have pre := v.right.right.left
  have post := v.right.right.right
  have f : PT R x (fun i => field (a i).room) :=
    c.subNat ((Tree.root_pt true t).addNat (Tree.root_pt false t))
  have p := pre.append (Tree.filled_pt d t f)
  have w := u.subNat (PT.const h.input (field 1))
  have l : PT R x (fun i => ((a i).goL d).code) :=
    c.append (z.append (w.append ((k.subNat f).append
      ((Cell.left_pt j).pair ((Tree.lower_pt t).pair (p.pair ((Tree.upper_pt t).append post)))))))
  have r : PT R x (fun i => ((a i).goR d).code) :=
    c.append (z.append (w.append ((k.subNat f).append
      ((Cell.right_pt j).pair ((Tree.upper_pt t).pair ((p.append (Tree.lower_pt t)).pair post))))))
  exact select_pt code (same_pt u (PT.const h.input (field 0))) h
    (select_pt code (le_pt k f) h (select_pt code (le_pt z (Cell.mid_pt j)) l r))

theorem finish_pt (d : Bool) (h : PT R x (fun i => (a i).code)) :
    PT R x (fun i => (a i).finish d) := by
  have u := h.afterNat.afterNat.firstNat
  have k := h.afterNat.afterNat.afterNat.firstNat
  have v := h.afterNat.afterNat.afterNat.afterNat.right
  have t := v.left
  have g := (same_pt u (PT.const h.input (field 0))).ite
    (PT.const h.input (Tree.nil.code ++ Tree.nil.code))
    ((Tree.lower_pt t).append (Tree.upper_pt t))
  apply (((v.right.left.append (Tree.filled_pt d t k)).append g).append v.right.right).eq
  intro i; simp only [finish,decide_eq_true_eq]

theorem goal_pt (d : Bool) (h : PT R x (fun i => (a i).code))
    (hn : PT R x (fun i => ticks (a i).h)) :
    PT R x (fun i => (a i).goal d) := by
  let s := fun i m => ((a i).run d m).code
  let Ix := (i : ι) × Fin (a i).h
  have short : Short (fun j : Ix => R j.1) (fun j => s j.1 j.2.val) := by
    have r := ((h.firstNat.output.scale 16).inc 40)
    apply (((size_pt h).add (hn.count_bound.mul r)).pull (fun j : Ix => j.1)).mono
    intro j
    apply (cost _).trans
    apply (run_bound (a j.1) d j.2.val).1.trans
    have m := j.2.isLt
    simp only [length_field]
    exact Nat.add_le_add_left (Nat.mul_le_mul m.le (by omega)) _
  have g := step_pt (a := fun j : Ix => (a j.1).run d j.2.val) d (PT.id short)
  have b := hn.iter s h g
  exact (finish_pt (a := fun i => (a i).run d (a i).h) d b).eq fun i => final _ _

end Path.Cursor

theorem Tree.push_pt {t : ι → Tree} {J : ι → Cell} {C h z k : ι → ℕ} (d : Bool)
    (ht : PT R x (fun i => (t i).code)) (hJ : PT R x (fun i => (J i).code))
    (hC : PT R x (fun i => field (C i))) (hh : PT R x (fun i => ticks (h i)))
    (hz : PT R x (fun i => field (z i))) (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => (push (C i) d (z i) (h i) (t i) (J i) (k i)).code) := by
  let a := fun i => Path.Cursor.mk (C i) (z i) (h i) (k i) (J i) (t i) [] []
  have e := PT.const ht.input []
  have start : PT R x (fun i => (a i).code) :=
    hC.append (hz.append (hh.countNat.append (hk.append (hJ.pair (ht.pair (e.pair e))))))
  exact (Path.Cursor.goal_pt d start hh).eq (fun i => by simp [a,Path.Cursor.goal])

end IntervalSums.Adaptive
