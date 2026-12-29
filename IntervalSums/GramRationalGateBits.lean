/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGate
public import IntervalSums.EnumerateScaleBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of a rational subdivision gate

Every split adds two bits to the width budget. Only a quadratic
allowance in path length is needed even if each change of the lower
endpoint is charged separately. The cardinality power is capped
before it is evaluated.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Enumerate

variable {b c a D f : ℕ}

theorem bit_power (hD : D ≤ 2^b) (f : ℕ) :
    (D^4)^(min D (f+1)) ≤ 2^(b*4*(f+1)) := by
  rw [pow_mul,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hD 4) _).trans
    (Nat.pow_le_pow_right (by positivity) (min_le_right ..))

theorem degree_le (D f : ℕ) : degree D (2^f) ≤ f+1 := by
  apply (min_le_right ..).trans
  apply Nat.succ_le_succ
  apply Nat.clog_le_of_le_pow
  exact Nat.ceil_le.mpr (by simp)

theorem power_bits {s : Finset ℕ} (hs : s.card ≤ 2^a) (D f : ℕ) :
    Bits (a*(f+1)+1) ((s.card:ℚ)^degree D (2^f)) := by
  have he : s.card^degree D (2^f) ≤ 2^(a*(f+1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hs _).trans
      (Nat.pow_le_pow_right (by positivity) (degree_le D f))
  simpa only [Nat.cast_pow] using Bits.nat he

theorem need_bits {s : Finset ℕ} (hs : s.card ≤ 2^a) (D f : ℕ) {w : ℚ} (hw : Bits c w) :
    Bits (c+(a+1)+(a*(f+1)+1)) (w * 2^a * (s.card:ℚ)^degree D (2^f)) :=
  (hw.mul (Bits.twoPow a)).mul (power_bits hs D f)

theorem half_bits (u : Cell) (hl : Bits b u.lo) (hw : Bits c u.width) (j : Bool) :
    Bits (b+(c+2)) (half u j).lo ∧ Bits (c+2) (half u j).width := by
  have hh := hw.div (show Bits 2 2 by constructor <;> decide)
  refine ⟨?_,hh⟩
  cases j
  · exact hl.mono (by omega)
  exact hl.add hh

theorem follow_bits (u : Cell) (hl : Bits b u.lo) (hw : Bits c u.width) (p : List Bool) :
    Bits (b + (c+2*p.length)*p.length) (follow u p).lo ∧
    Bits (c+2*p.length) (follow u p).width := by
  induction p generalizing u b c with
  | nil => simpa [follow] using And.intro hl hw
  | cons j p ih =>
    obtain ⟨hl',hw'⟩ := half_bits u hl hw j
    obtain ⟨h₁,h₂⟩ := ih _ hl' hw'
    rw [List.length_cons,follow]
    exact ⟨h₁.mono (by nlinarith),h₂.mono (by omega)⟩

theorem refined_bits (u : Cell) (hl : Bits b u.lo) (hw : Bits c u.width)
    {v : ℚ} (hv : Bits b v) (D f : ℕ) (s : Finset ℕ) (p : List Bool)
    (hp : p.length ≤ f+1) :
    let l := b + (c+2*(f+1))*(f+1)
    let w := c + 2*(f+1) + (f+2)
    Bits (l+(b+l+w+1+w)) (refine (follow u p) (levels D (f+1-p.length) s) v) := by
  intro l w
  obtain ⟨hl',hw'⟩ := follow_bits u hl hw p
  have ha := hl'.mono (by unfold l; gcongr : b+(c+2*p.length)*p.length ≤ l)
  have he := (levels_le D (f+1-p.length) s).trans (Nat.sub_le ..)
  have hg := hw'.div (Bits.twoPow (levels D (f+1-p.length) s))
  have hg' := hg.mono (by unfold w; omega : _ ≤ w)
  exact ha.add ((Bits.nat (((hv.sub ha).div hg').floor)).mul hg')

end IntervalSums.Anchor.Subdivision.Slice.Rational
