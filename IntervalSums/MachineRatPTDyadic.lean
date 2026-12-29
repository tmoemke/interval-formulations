/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTPower
public import IntervalSums.CutDyadic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational parameters of the counter lists

The controller computes scale levels, precision and multiplicities
from binary inputs. Zero total weight gives every query exactly one
copy under the total division convention.
-/

namespace IntervalSums.Machine
open CutDyadic

variable {ι : Type} {R n u m h d K k : ι → Nat} {x : ι → Tape} {ε δ s : ι → Rat}

theorem PT.coverRat (hs : PT R x (fun i => ratField (s i))) :
    PT R x (fun i => ticks (CutDyadic.cover (s i))) := hs.ceilRat.tickClog

theorem PT.cutLevel (hu : PT R x (fun i => field (u i)))
    (hs : PT R x (fun i => ratField (s i))) :
    PT R x (fun i => ticks (level (u i) (s i))) :=
  (hs.minRat hu.natRat).coverRat

theorem PT.cutResolution (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => ticks (resolution (ε i))) := by
  have hh : PT R x (fun _ => ratField 8) := PT.const he.input _
  exact (hh.divRat he).coverRat

theorem PT.cutPrecision (hc : PT R x (fun i => field (K i)))
    (hd : PT R x (fun i => field (d i))) (hb : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => field (precision (K i) (d i) (δ i))) := by
  have hh : PT R x (fun _ => ratField 24) := PT.const hc.input _
  exact ((hh.mulRat hc.natRat).divRat (hb.divRat hd.natRat)).ceilRat

theorem PT.maxNat (h : PT R x (fun i => field (m i))) (g : PT R x (fun i => field (n i))) :
    PT R x (fun i => field (max (m i) (n i))) := by
  apply ((h.ltNat g).ite g h).eq
  intro i
  by_cases hh : m i < n i
  · simp [hh,max_eq_right hh.le]
  · simp [hh,max_eq_left (le_of_not_gt hh)]

theorem PT.minNat (h : PT R x (fun i => field (m i))) (g : PT R x (fun i => field (n i))) :
    PT R x (fun i => field (min (m i) (n i))) := by
  apply ((h.ltNat g).ite h g).eq
  intro i
  by_cases hh : m i < n i
  · simp [hh,min_eq_left hh.le]
  · simp [hh,min_eq_right (le_of_not_gt hh)]

theorem PT.cutCopies {I : ι → Type} [∀ i, Fintype (I i)] {ω : (i : ι) → I i → Rat}
    {q : (i : ι) → I i}
    (hm : PT R x (fun i => field (Fintype.card (I i))))
    (hw : PT R x (fun i => ratField (ω i (q i))))
    (hs : PT R x (fun i => ratField (∑ v, ω i v))) :
    PT R x (fun i => field (CutDyadic.copies (ω i) (q i))) := by
  have one : PT R x (fun _ => field 1) := PT.const hm.input _
  exact one.maxNat (hm.scaleRat (hw.divRat hs)).ceilRat

end IntervalSums.Machine
