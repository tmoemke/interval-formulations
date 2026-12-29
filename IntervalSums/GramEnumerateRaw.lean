/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumeratePanel
public import IntervalSums.GramRationalReader
public import IntervalSums.UniformRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating ordinary and compressed raw columns

The rational header computes the alphabets. The equalities used
to cast their types back to the original physical header are erased.
-/
namespace IntervalSums.Signed.Gram.Raw
open Anchor.Subdivision Anchor.Subdivision.Slice.Rational.Record Upper Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m : ℕ} (d : Fin (IntervalSums.Full.cap m)) (M L f : ℕ)
    (c : Slice.Rational.Cell)
local notation "a" => (m-d.val/2)
local notation "H" => PhysicalHeader.mk L f c.real

def rawFintype : Fintype (Origin.RawColumns d M H) := by
  letI := panels a (D M d.val) f (2^L)
  letI := fullRows c a (D M d.val) L f (U M d.val) (by unfold D; omega)
  change Fintype (Option (Answers a (D M d.val) f (2^L)) ×
    Option (Slice.Row a (D M d.val) L f c.real (2^a) 0 (U M d.val)))
  infer_instance

def rawEq : DecidableEq (Origin.RawColumns d M H) := by
  letI := panelEq a (D M d.val) f (2^L)
  letI := rowEq c a (D M d.val) L f (2^a) 0 (U M d.val)
  change DecidableEq (Option (Answers a (D M d.val) f (2^L)) ×
    Option (Slice.Row a (D M d.val) L f c.real (2^a) 0 (U M d.val)))
  infer_instance

def smallFintype (n : ℕ) : Fintype (Origin.SmallRaw n d M H) := by
  letI := panels a (D M d.val) f (n+2)
  letI := fullRows c a (D M d.val) L f (U M d.val) (by unfold D; omega)
  change Fintype (Option (Answers a (D M d.val) f (n+2)) ×
    Option (Slice.Row a (D M d.val) L f c.real (2^a) 0 (U M d.val)))
  infer_instance

def smallEq (n : ℕ) : DecidableEq (Origin.SmallRaw n d M H) := by
  letI := panelEq a (D M d.val) f (n+2)
  letI := rowEq c a (D M d.val) L f (2^a) 0 (U M d.val)
  change DecidableEq (Option (Answers a (D M d.val) f (n+2)) ×
    Option (Slice.Row a (D M d.val) L f c.real (2^a) 0 (U M d.val)))
  infer_instance

variable (T : ℕ → ℚ) (i j p q : ℕ) {d₀ : Fin (IntervalSums.Full.cap m)} {H₀ : PhysicalHeader}
    (hd : d = d₀) (hh : computedHeader T i j p q d M = H₀)

@[macro_inline] def rawAt : Fintype (Origin.RawColumns d₀ M H₀) :=
  hd ▸ hh ▸ rawFintype d M (Anchor.localBits (D M d.val)) (rootDepth T i j p q)
    (rootCell (T i) (rootDepth T i j p q))

@[macro_inline] def rawAtEq : DecidableEq (Origin.RawColumns d₀ M H₀) :=
  hd ▸ hh ▸ rawEq d M (Anchor.localBits (D M d.val)) (rootDepth T i j p q)
    (rootCell (T i) (rootDepth T i j p q))

@[macro_inline] def smallAt (n : ℕ) : Fintype (Origin.SmallRaw n d₀ M H₀) :=
  hd ▸ hh ▸ smallFintype d M (Anchor.localBits (D M d.val)) (rootDepth T i j p q)
    (rootCell (T i) (rootDepth T i j p q)) n

@[macro_inline] def smallAtEq (n : ℕ) : DecidableEq (Origin.SmallRaw n d₀ M H₀) :=
  hd ▸ hh ▸ smallEq d M (Anchor.localBits (D M d.val)) (rootDepth T i j p q)
    (rootCell (T i) (rootDepth T i j p q)) n

end IntervalSums.Signed.Gram.Raw
