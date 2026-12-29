/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramRequest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the coordinates of the scalar formulation

The scan uses the list of queries, so both endpoints are counted even
when they agree. Empty levels and physical coordinates use the unscaled
cut position. Rational division is total at zero.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram
variable {ι : Type} {R n h t : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {u : (i : ι) → I i} {w : ι → Bool}

namespace Request
variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)
def weight (h : ℕ) (u : I) := if p.d.level p.ε p.qs u = h then p.d.mass u else 0
def entry (u : I) := Frame.encode (ticks (p.d.level p.ε p.qs u)) (p.row u)
end Request

theorem weight_pt (hv : PT R x (fun i => (p i).entry (u i)))
    (hh : PT R x (fun i => field (h i))) :
    PT R x (fun i => ratField ((p i).weight (h i) (u i))) :=
  (hv.left.countNat.decNatEq hh).decRat hv.right.left (b := fun _ => 0) (PT.const hv.input _)

variable [∀ i, Fintype (I i)]

theorem total_pt (he : PT R x (fun i => table (p i).entry (p i).qs.data))
    (hh : PT R x (fun i => field (h i))) :
    PT R x (fun i => ratField (∑ u, (p i).weight (h i) u)) := by
  let ix := fun j : StepIndex (fun i => (p i).qs.data) => j.1
  have z := he.localInput
  exact PT.sumInput (fun i => (p i).qs) he _ (weight_pt z.left (z.right.comp (hh.pull ix)))

theorem below_pt (a : Bool) (he : PT R x (fun i => table (p i).entry (p i).qs.data))
    (hh : PT R x (fun i => field (h i))) (ht : PT R x (fun i => field (t i))) :
    PT R x (fun i => ratField (∑ u, if (p i).d.endpoints (u,a) < t i then
      |(p i).weight (h i) u| else 0)) := by
  let l := fun i => (p i).qs.data
  let ix := fun j : StepIndex l => j.1
  have z := he.localInput
  have hw := (weight_pt z.left (z.right.comp (hh.pull ix))).absRat
  have ha : PT (fun j => R (ix j)) (fun j => Frame.encode
      ((p (ix j)).entry (record l j)) (x (ix j)))
      (fun j => field ((p (ix j)).d.endpoints (record l j,a))) := by
    cases a
    · exact z.left.right.right.left
    · exact z.left.right.right.right
  have low := ha.ltNat (z.right.comp (ht.pull ix))
  exact PT.sumInput (fun i => (p i).qs) he _
    (low.decRat hw (b := fun _ => 0) (PT.const z.input _))

theorem eval_pt (he : PT R x (fun i => table (p i).entry (p i).qs.data))
    (hn : PT R x (fun i => field (n i))) (hw : PT R x (fun i => [w i]))
    (hh : PT R x (fun i => field (h i))) (ht : PT R x (fun i => field (t i))) :
    PT R x (fun i => ratField ((p i).d.coords (p i).ε (p i).qs (w i) (h i) (t i))) := by
  have mass := total_pt he hh
  have pos := (PT.const he.input (ratField 0)).ltRat mass
  have f := (below_pt true he hh ht).addRat (below_pt false he hh ht)
  have m := hn.natRat.divRat mass
  have c := pos.decRat (ht.natRat.addRat (m.mulRat f)) ht.natRat
  apply (hw.ite c ht.natRat).eq
  intro i
  simp only [Signed.Gram.Input.coords,Raw.coordinate,Fintype.sum_prod_type,Fintype.sum_bool,
    Finset.sum_add_distrib,Request.weight]
  cases w i <;> simp

end IntervalSums.Machine.GramLP
