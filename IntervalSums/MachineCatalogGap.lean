/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalog
public import IntervalSums.MachineScaleLogic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating the ordinary gap alphabet

Only the mantissa and exponent counts are used as loop bounds.
Reconstructed values, including the cut-off, remain in binary.
-/
namespace IntervalSums.Machine.Catalog
open Enumerate Words.Dimensions
variable {ι : Type} {R H D : ι → ℕ} {x : ι → Tape}

theorem gap_pt (hd : ∀ i, 0 < D i) {p : (i : ι) → Gap.Code (D i) (H i)}
    (hh : PT R x (fun u => ticks (H u))) (h : PT R x (fun u => ticks (D u)))
    (g : PT R x (fun u => pairKey fin fin (p u))) :
    PT R x (fun u => table gap (Gap.decode (hd u) (p u)).toList) := by
  have t := g.left
  have a := g.right.countNat
  have val := a.mulNat t.powTwo
  have b := val.ltNat (tick_add hh (b := fun _ => 1) (PT.const h.input _)).powTwo
  have z := t.countNat.decNatEq (m := fun _ => 0) (PT.const h.input _)
  have f := (Words.Threshold.tick_sub h (b := fun _ => 1) (PT.const h.input _)).powTwo.decNatLe a
  have check : PT R x (fun i => [decide (Gap.valid (p i))]) := b.decAnd (z.decOr f)
  apply (check.ite (val.pair (PT.const h.input [])) (PT.const h.input [])).eq
  intro i
  by_cases hv : Gap.valid (p i)
  · rw [Gap.decode,dif_pos hv,decide_eq_true hv,if_pos rfl]
    rfl
  · rw [Gap.decode,dif_neg hv,decide_eq_false hv,if_neg (by decide)]
    rfl

theorem gaps_pt (hd : ∀ i, 0 < D i)
    (hh : PT R x (fun u => ticks (H u))) (h : PT R x (fun u => ticks (D u)))
    (hb : Bound R (fun u => 2^D u)) :
    PT R x (fun u => table gap (gaps (H u) (hd u)).entries) := by
  have z := (tick_add hh (b := fun _ => 2) (PT.const h.input _)).finRows.depProduct
    (h.powTwo.ticksNat hb).finRows
  let l := fun u => (List.finRange (H u+2)).product (List.finRange (2^D u))
  let ix := fun j : StepIndex l => j.1
  have v := z.localInput
  have q := gap_pt (fun j => hd (ix j)) (p := fun j => record l j)
    (v.right.comp (hh.pull ix)) (v.right.comp (h.pull ix)) v.left
  exact z.filterMapRows (B := fun u => Ordinary.Gap (D u) (H u)) (f := fun _ => gap)
    (fun u => Gap.decode (hd u)) q

theorem state_inj {S : Type} {n H D : ℕ} {e : S → Tape} (h : Function.Injective e) :
    Function.Injective (state (n := n) (H := H) (D := D) e) := by
  have hg : Function.Injective (gap (H := H) (D := D)) :=
    fun _ _ he => Subtype.ext (Path.Counter.field_inj he)
  exact fun _ _ he => Ordinary.State.code_inj
    (pair_inj fin_inj (pair_inj fin_inj (pair_inj fin_inj (pair_inj h
      (pair_inj h (pair_inj hg hg))))) he)

end IntervalSums.Machine.Catalog
