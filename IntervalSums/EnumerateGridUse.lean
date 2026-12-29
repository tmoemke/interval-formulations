/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateGridBits
public import IntervalSums.RationalValue
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit sizes in the two uses of a grid

The comparison for a local bill opens a new grid. Inherited
verification instead decodes the grid from a header. Both use a
common budget for coordinates, precision, and width.
-/
namespace IntervalSums.Enumerate
open Packets

def gridBase (b z m : ℕ) := b+5 + 2*coordBits b z + resolutionBits m + 2
def gridBits (b z m : ℕ) := 7 * gridBase b z m

variable {b n m k z B : ℕ} {S A I Z : Type} [Fintype Z]

theorem grid_within {R : ℕ} (hR : 1024 ≤ R) (hb : b ≤ R) (hz : z ≤ R)
    (hm : m ≤ 20+b) : Within R (gridBits b z m) 500 := by
  have h₁ : Within R (coordBits b z) 100 := by unfold coordBits; bound_poly
  have h₂ : Within R m 3 := hm.trans
    (Within.add (by omega) (Within.one (by omega : 20 ≤ R)) (Within.one hb))
  unfold gridBits gridBase resolutionBits Full.cap
  bound_poly

theorem grid_coordinates (hn : n ≤ 2^b) {v : Z → ℚ} (hv : ∀ z, Bits b (v z))
    (e : Z → ℕ) (h : ℕ) (cuts : Fin 3 → Z → ℕ) {t : ℕ} (ht : t ≤ n+1) :
    Bits (coordBits b (Fintype.card Z)) (coord n (heightWeight e v h) cuts t) :=
  coord_bits hn (weighted_bits hv e h) cuts ht

theorem name_bounds {T : ℕ → ℚ} (hn : n ≤ 2^b)
    (hT : ∀ t ≤ n+1, Bits (coordBits b z) (T t)) {l : ℕ} (hl : l ≤ n+1)
    (u : Header n) {s j : ℕ} (hu : headerName T l u = some (s,j)) :
    s+1 ≤ gridBase b z m ∧ j ≤ 2^(2*gridBase b z m) := by
  rcases u with _|⟨d,r⟩
  · contradiction
  have he := (hT l hl).div (Bits.twoPow d.val)
  have hp := d.isLt.trans_le (digits_le hn)
  unfold headerName at hu
  cases hu
  refine ⟨by unfold gridBase; omega,?_⟩
  apply (Nat.sub_le _ _).trans
  exact he.floor.trans (Nat.pow_le_pow_right (by decide) (by unfold gridBase; omega))

theorem lookup_bits {T : ℕ → ℚ} (hn : n ≤ 2^b)
    (hT : ∀ t ≤ n+1, Bits (coordBits b z) (T t)) {l t : ℕ} (hl : l ≤ n+1)
    (ht : t ≤ n+1) (hk : k < Full.cap m) (u : Header n) :
    lookup T (precision m k) (headerName T l u) t ≤ 2^gridBits b z m := by
  cases he : headerName T l u with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨s,j⟩ := p
    obtain ⟨hs,hj⟩ := name_bounds (m:=m) hn hT hl u he
    have hg := (Bits.twoPow s).mono hs
    have hr := Bits.nat (precision_le hk)
    have hw := ((hT t ht).sub ((Bits.nat hj).mul hg)).div (hg.div hr)
    exact hw.floor.trans
      (Nat.pow_le_pow_right (by decide) (by unfold gridBits gridBase; omega))

theorem test_bits {T : ℕ → ℚ}
    (hT : ∀ t ≤ n+1, Bits (coordBits b z) (T t)) {l r : ℕ}
    (hl : l ≤ n+1) (hr : r ≤ n) (hk : k < Full.cap m)
    {v : ℕ} (hv : v ≤ 2^(resolutionBits m+1)) :
    let g := (2:ℚ)^dyadic (T (r+1) - T l)
    Bits (gridBits b z m) ((⌊T l/g⌋₊:ℚ)*g + v * (g/precision m k)) := by
  intro g
  have hd := dyadic_le (hT (r+1) (by omega)) (hT l hl)
  have hg : Bits (gridBase b z m) g :=
    (Bits.twoPow _).mono (by unfold gridBase; omega)
  have h₁ := (Bits.nat ((hT l hl).div hg).floor).mul hg
  have h₂ := (Bits.nat hv).mul (hg.div (Bits.nat (precision_le hk)))
  exact (h₁.add h₂).mono (by unfold gridBits gridBase; omega)

end IntervalSums.Enumerate
