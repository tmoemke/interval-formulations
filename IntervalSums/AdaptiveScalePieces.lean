/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleTree
public import IntervalSums.AdaptiveCellPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Emitting one weighted breakpoint per occupied node -/
namespace IntervalSums.AdaptiveScale.Carry
open Adaptive Machine

def fragment (d : Bool) (b m : ℕ) (I : Cell) : Mark → Tape
  | none => []
  | some (p,q) => table counted [row d b m I p q]

theorem emit (d : Bool) (b m : ℕ) (t : Tree) (J : Cell) :
    (Cell.scan.visit t J).flatMap (fun v => fragment d b m v.1 v.2) =
      table counted (pieces d b m t J) := by
  induction t generalizing J with
  | nil => rfl
  | node p q l r il ir =>
    rw [Scan.visit,List.flatMap_cons,List.flatMap_append]
    change table counted [row d b m J p q] ++
      ((Cell.scan.visit l J.left).flatMap _ ++ (Cell.scan.visit r J.right).flatMap _) = _
    rw [il,ir,← table_append,← table_append]; rfl

variable {ι : Type} {R b m : ι → ℕ} {x : ι → Tape} {t : ι → Tree} {J : ι → Cell}

theorem span_pt (d : Bool) (hb : PT R x (fun i => field (b i)))
    (hm : PT R x (fun i => field (m i))) (hJ : PT R x (fun i => (J i).code)) :
    PT R x (fun i => field (span d (b i) (m i) (J i))) := by
  unfold Cell.code at hJ
  cases d
  · exact (hb.addNat hm).subNat hJ.firstNat
  · exact (hJ.afterNat.addNat (PT.const hb.input (field 1))).subNat hb

theorem pieces_pt (d : Bool) (ht : PT R x (fun i => (t i).code))
    (hJ : PT R x (fun i => (J i).code)) (hb : PT R x (fun i => field (b i)))
    (hm : PT R x (fun i => field (m i))) :
    PT R x (fun i => table counted (pieces d (b i) (m i) (t i) (J i))) := by
  let f := fun (i : ι) (v : Cell × Mark) => fragment d (b i) (m i) v.1 v.2
  refine (Scan.emit (a := J) Cell.fast ht hJ (Cell.size_pt hJ) f ?_).eq
    (fun i => emit d _ _ _ _)
  intro I ix y v ho hc hr
  have hs := span_pt (J := fun i => (v i).1) d
    (ho.comp (hb.pull ix)) (ho.comp (hm.pull ix)) hc
  apply mark_pt (f := fun i => fragment d (b (ix i)) (m (ix i)) (v i).1) hr
  · exact PT.const ho.input []
  · intro U u p q hp hq
    have hu := hs.pull u
    cases d
    · exact (hu.pair hq).pair (PT.const hu.input [])
    · exact (hu.pair hp).pair (PT.const hu.input [])

end IntervalSums.AdaptiveScale.Carry
