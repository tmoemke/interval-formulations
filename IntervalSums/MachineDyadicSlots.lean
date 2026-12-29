/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicPeak
public import IntervalSums.MachineDyadicSource
public import IntervalSums.CutSizeSlots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the slot map by summing the earlier largest increments

The equality is with the strictly increasing map used in the size
theorem. The construction uses only binary arithmetic on increments,
including the computation at the last cut.
-/

namespace IntervalSums.Machine.Dyadic
open CutSize Words.Lists Words.Dimensions Path.Counter

variable {ι : Type} {R n k : ι → Nat} {x : ι → Tape}
    {w : (i : ι) → Fin (n i) → Nat}

theorem prefixPT (hw : PT R x (fun i => stepTable (w i)))
    (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => field (slots (w i) (k i))) := by
  let l := fun i => List.finRange (n i)
  let f := fun i (j : Fin (n i)) => if j.val < k i then w i j else 0
  let idx := fun v : StepIndex l => v.1
  unfold stepTable assoc at hw
  have z := hw.localInput
  have t := z.left.left.ltNat (z.right.comp (hk.pull idx))
  have a := (t.ite z.left.right (PT.const z.input (field 0))).eq
    (z := fun v => field (f v.1 (record l v))) (by
      intro v
      simp only [idx,l,f,decide_eq_true_eq]
      split <;> rfl)
  have s := hw.sumMapRat (fun i j => (f i j : ℚ)) a.natRat
  apply (hk.addNat s.numerator).eq
  intro i
  rw [(Source.order _).sum (f i),Rat.num_natCast,Int.natAbs_natCast]
  rfl

theorem slotTablePT (hw : PT R x (fun i => stepTable (w i))) :
    PT R x (fun i => slotTable (n i) (slots (w i))) := by
  have d := hw
  unfold stepTable assoc at d
  have hn := d.size.eq (z := fun i => ticks (n i)) (fun i => by rw [List.length_finRange])
  have cuts := range_pt (tick_add hn (b := fun _ => 1) (PT.const hn.input _))
  let idx := fun j : StepIndex (fun i => List.range (n i+1)) => j.1
  have z := cuts.localInput
  have k := z.left.countNat
  exact cuts.tabulate _ (k.pair (prefixPT (z.right.comp (hw.pull idx)) k))

theorem slotsPT {N B : ι → Nat}
    {C G V : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    (a : (i : ι) → Layout (V i) (G i) (C i) (N i) (B i) (n i))
    (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => slotTable (n i) (slots (peak (a i)))) := by
  unfold Layout.input at h
  exact slotTablePT (peaksPT a h.right.right)

end IntervalSums.Machine.Dyadic
