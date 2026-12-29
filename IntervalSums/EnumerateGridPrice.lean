/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateGridUse
public import IntervalSums.RationalDemand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths in the concrete checker and local price tests
-/
namespace IntervalSums.Enumerate.PriceData
open Protocol Packets

variable {b n m k H : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (F : PriceData P L w) (hn : n ≤ 2^b) (hv : ∀ z, Bits b (F.weight z))

include hn hv

theorem eval_bits (h t : ℕ) (ht : t ≤ n+1) :
    Bits (coordBits b (Fintype.card Z)) (F.coords.eval h t) :=
  grid_coordinates hn hv F.level h F.cuts ht

theorem opening_bits (m h l u : ℕ) (hl : l ≤ n+1) (hu : u ≤ n+1) {s j : ℕ}
    (ho : originName (F.coords.eval h) l u = some (s,j)) :
    s+1 ≤ gridBase b (Fintype.card Z) m ∧ j ≤ 2^(2*gridBase b (Fintype.card Z) m) := by
  have ha := F.eval_bits hn hv h l hl
  have hb := dyadic_le (F.eval_bits hn hv h (u-1+1) (by omega)) ha
  unfold originName at ho
  cases ho
  refine ⟨by unfold gridBase; omega,?_⟩
  apply (ha.div (Bits.twoPow _)).floor.trans
  exact Nat.pow_le_pow_right (by decide) (by unfold gridBase; omega)

theorem name_bits (u : Tag n m) (e d : ℕ) {l : ℕ} (hl : l ≤ n+1) {s j : ℕ}
    (he : F.coords.name u e l k d = some (s,j)) :
    s+1 ≤ gridBase b (Fintype.card Z) m ∧ j ≤ 2^(2*gridBase b (Fintype.card Z) m) :=
  name_bounds hn (F.eval_bits hn hv (e+d-k)) hl _ he

theorem request_bits (u : Tag n m) (e d : ℕ) {l t : ℕ} (hl : l ≤ n+1)
    (ht : t ≤ n+1) (hk : k < Full.cap m) (p : Fin 96) (i : Fin 3) :
    (F.coords.request u e l k d p i).grid t ≤ 2^gridBits b (Fintype.card Z) m :=
  lookup_bits hn (F.eval_bits hn hv (e+d-k)) hl ht hk _

theorem comparison_bits (u : Tag n m) (e h : ℕ) {l r : ℕ} (hl : l ≤ n+1) (hr : r ≤ n)
    (hk : k < Full.cap m) (p : Fin 96) (i : Fin 3) (a : ℕ) :
    let T := F.coords.eval h
    let g := (2:ℚ)^dyadic (T (r+1) - T l)
    let v := report u e k p i a
    Bits (gridBits b (Fintype.card Z) m) ((⌊T l/g⌋₊:ℚ)*g + v * (g/precision m k)) :=
  test_bits (F.eval_bits hn hv h) hl hr hk (read_le hk e u.2.2.val u.1 0 p i a)

theorem test_rhs_bits (h : ℕ) (i : Fin 3) (z : Z) :
    Bits (coordBits b (Fintype.card Z)) (F.coords.eval h (F.cuts i z)) := by
  apply F.eval_bits hn hv
  rw [F.cuts_eq,← Rounding.physical_val]
  exact (Rounding.physical P i z).isLt.le

end IntervalSums.Enumerate.PriceData
