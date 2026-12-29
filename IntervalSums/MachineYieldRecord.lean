/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleRestore
public import IntervalSums.MachineLPPanels
public import IntervalSums.MachineYieldBuckets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Encodings for the two sorts of auxiliary records -/
namespace IntervalSums.Machine.Yield
open Signed.Gram TurnRead.Physical.Direct Upper Upper.NamedKey.GridFit
open Anchor.Subdivision Comparison.Pivot.Band Single ReaderData

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M f L : ι → ℕ} {x : ι → Tape}
    {d d₀ : (i : ι) → Fin (Full.cap (m i))} {H₀ : ι → PhysicalHeader}
    {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ} {s v : (i : ι) → Span (n i)}

section
variable {n m M : ℕ} {d d₀ : Fin (Full.cap m)} {H₀ H₁ : PhysicalHeader}

def rawKey (e : Origin.RawColumns d M H₀) :=
  Frame.encode (Catalog.opt Physical.marking e.1) (Catalog.opt Physical.row e.2)

def shortKey (e : Origin.SmallRaw n d M H₀) :=
  Frame.encode (Catalog.opt Physical.small e.1) (Catalog.opt Physical.row e.2)

theorem rawKey_inj : Function.Injective (rawKey (d := d) (M := M) (H₀ := H₀)) :=
  Catalog.pair_inj (Catalog.opt_inj Physical.marking_inj) (Catalog.opt_inj Physical.row_inj)

theorem shortKey_inj : Function.Injective (shortKey (n := n) (d := d) (M := M) (H₀ := H₀)) :=
  Catalog.pair_inj (Catalog.opt_inj Physical.small_inj) (Catalog.opt_inj Physical.row_inj)

theorem rawCast (a : d = d₀) (b : H₁ = H₀) (e : Origin.RawColumns d₀ M H₀) :
    rawKey e = rawKey (b.symm ▸ (a.symm ▸ e : Origin.RawColumns d M H₀) :
      Origin.RawColumns d M H₁) := by
  subst d₀ H₀
  rfl

theorem shortCast (b : H₁ = H₀) (e : Origin.SmallRaw n d M H₀) :
    shortKey e = shortKey (b.symm ▸ e : Origin.SmallRaw n d M H₁) := by
  subst H₀
  rfl

end

theorem restore {e : (i : ι) → Origin.SmallRaw (n i) (d i) (M i) ⟨L i,f i,(c i).real⟩}
    (ht : Coordinates R x T) (hL : PT R x (fun i => ticks (L i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (he : PT R x (fun i => shortKey (e i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => rawKey (Raw.restore (T i) (d i) (M i) (L i) (f i) (c i) (e i))) :=
  (restore_pt (v := e) ht hL hf hc he.left hb).pair he.right

end
end IntervalSums.Machine.Yield
