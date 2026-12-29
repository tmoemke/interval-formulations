/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single right-to-left pass for a query

An emptiness bit distinguishes the first scale read. No positivity or
boundedness condition on the query is needed for the computation theorem.
-/
namespace IntervalSums.Machine
open Scale.Rational Dot

namespace ScalePT

def state (r a : ℚ) (l : List ℚ) : Tape :=
  Frame.encode (Frame.encode (ratField r) (ratField a))
    (Frame.encode [l.isEmpty]
      (Frame.encode (ratField (l.headD 0)) (ratField (compress r a l))))

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {a r : ι → ℚ} {l : ι → List ℚ}

theorem state_short (hr : Short R (fun i => ratField (r i)))
    (ha : Short R (fun i => ratField (a i))) (hl : Short R (fun i => table ratField (l i))) :
    Short R (fun i => state (r i) (a i) (l i)) := by
  have hn : Bound R (fun i => (l i).length) := hl.mono (fun i => by
    simpa only [List.length_map] using! rows_length ((l i).map ratField))
  have hb := ((((hl.scale 2).add (((hr.add ha).inc 1).mul hn)).inc 2).scale 4).inc 3
  have hf : Short R (fun i => [(l i).isEmpty]) := Bound.const R 1
  apply (hr.pair ha).pair
  apply hf.pair
  apply Short.pair
  · refine hb.mono (fun i => Nat.le_trans (encoded_upper _) ?_)
    have := width_compress (r i) (a i) (l i)
    dsimp only
    omega
  · refine hb.mono (fun i => Nat.le_trans (encoded_upper _) ?_)
    have := width_compress (r i) (a i) (l i)
    dsimp only
    omega

theorem step {s : ι → ℚ}
    (hs : Short R (fun i => ratField (s i)))
    (ht : Short R (fun i => state (r i) (a i) (l i))) :
    PT R (fun i => Frame.encode (ratField (s i)) (state (r i) (a i) (l i)))
      (fun i => state (r i) (a i) (s i :: l i)) := by
  unfold state at *
  have z := PT.id (hs.pair ht)
  have c := z.right.left
  have v := z.right.right
  have one : PT R _ (fun _ => ratField 1) := PT.const z.input _
  have base := one.minRat (c.right.divRat z.left)
  have factor := c.left.minRat (v.right.left.divRat z.left)
  have next := v.left.ite base (base.maxRat (factor.mulRat v.right.right))
  apply (c.pair ((PT.const z.input [false]).pair (z.left.pair next))).eq
  intro i
  cases l i <;> rfl

end ScalePT

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {a r : ι → ℚ} {l : ι → List ℚ}

theorem PT.compressRat (hr : PT R x (fun i => ratField (r i)))
    (ha : PT R x (fun i => ratField (a i))) (hl : PT R x (fun i => table ratField (l i))) :
    PT R x (fun i => ratField (compress (r i) (a i) (l i))) := by
  let s := fun i => ScalePT.state (r i) (a i)
  have init : PT R x (fun i => s i []) :=
    (hr.pair ha).pair (PT.const hr.input
      (Frame.encode [true] (Frame.encode (ratField 0) (ratField 0))))
  have hs := ScalePT.state_short (hr.output.pull (fun j : Back l => j.1))
    (ha.output.pull (fun j : Back l => j.1)) hl.suffixShort
  have h := hl.foldRight s init (ScalePT.step hl.reverseTable.localInput.left.output hs)
  unfold s ScalePT.state at h
  exact h.right.right.right

end IntervalSums.Machine
