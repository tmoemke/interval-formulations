/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OverlapVerificationGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical rows for every source occurrence

Fix the catalogue coordinates before choosing an objective. At each
occurrence a physical witness supplies the nonnegative row, or an unused
occurrence stores the empty row. Both choices support a reading.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Anchor.Subdivision Anchor.Subdivision.Witness
  Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

structure Holder (m P : ℕ) (Ω : Type) (H : PhysicalHeaders m) (i : Source m) where
  row : Ω → Option (Row (family m) H P i) → ℝ
  nonneg : ∀ ω c, 0 ≤ row ω c

namespace Holder

variable {m P : ℕ} {Ω : Type} (H : PhysicalHeaders m) (i : Source m)

def blank : Holder m P Ω H i where
  row := unused (emptyRow (RawRole.allocation (family m) i.2) (RawRole.header H i.2) P i.1)
  nonneg _ _ := ite_nonneg zero_le_one le_rfl

def readBlank : Reading (blank (P := P) (Ω := Ω) H i).row (LocalData.Request i) :=
  inactive (emptyRow (RawRole.allocation (family m) i.2) (RawRole.header H i.2) P i.1)
    (perfect (m-i.1.val/2)).leftOf

def inputBlank : Input (readBlank (P := P) (Ω := Ω) H i).R.ord
    (readBlank (P := P) (Ω := Ω) H i).R.allows :=
  Input.empty rfl

theorem blank_weight (ω : Ω) : (readBlank (P := P) H i).weight ω = 1 := rfl

variable {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P i.1.val) (m-i.1.val/2)
      (RawRole.header H i.2).d (RawRole.header H i.2).f (perfect (m-i.1.val/2)).size
      (g ω) (RawRole.header H i.2).c)
    (hz : ∀ ω, Monotone (z ω))
    (seed : Seed (U P i.1.val) (pos_U P i.1.val))

def phys : Holder m P Ω H i where
  row := physical (RawRole.allocation (family m) i.2) (RawRole.header H i.2) W hz seed
  nonneg ω := (Indexed.equations _ _ ((W ω).usesForget (hz ω)
    (RawRole.allocation (family m) i.2).selected
    (RawRole.allocation (family m) i.2).excess seed)).nonneg

theorem phys_row : (phys H i W hz seed).row =
    physical (RawRole.allocation (family m) i.2) (RawRole.header H i.2) W hz seed := rfl

end Holder
end
end IntervalSums.Upper.NamedKey.GridFit
