/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBox
public import IntervalSums.RationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounded exponents in the rational subdivision checker

The local bit budget is only needed up to the remaining depth. In the
large-cell test, once the cardinality power exceeds the root width,
the strict comparison is settled. Neither computation needs a power
with an unrestricted moment parameter in the exponent.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset

def bits (D f : ℕ) :=
  min f (Nat.clog 2 ((D^4)^(min D (f+1))))

theorem bits_eq (D f : ℕ) : bits D f = min f (localBits D) := by
  unfold bits localBits
  by_cases hd : D ≤ f+1
  · rw [min_eq_left hd]
  rw [min_eq_right (by omega : f+1 ≤ D)]
  have hw : 2 ≤ D^4 := (show 2 ≤ D by omega).trans (Nat.le_self_pow (by decide) D)
  have he (j : ℕ) (hj : f+1 ≤ j) : f ≤ Nat.clog 2 ((D^4)^j) := by
    by_contra! h
    have hu := Nat.le_pow_clog (by decide : 1 < 2) ((D^4)^j)
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by omega : Nat.clog 2 ((D^4)^j) < j)
    exact (hu.trans_lt ht).not_ge (Nat.pow_le_pow_left hw _)
  rw [min_eq_left (he _ le_rfl),min_eq_left (he _ (by omega))]

def levels (D f : ℕ) (s : Finset ℕ) := if s.card ≤ D^4 then bits D f else 0

theorem levels_eq (D f : ℕ) (s : Finset ℕ) :
    levels D f s = Subdivision.levels D (localBits D) f s := by
  simp only [levels,Subdivision.levels,bits_eq]

theorem levels_le (D f : ℕ) (s : Finset ℕ) : levels D f s ≤ f := by
  unfold levels bits
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

def degree (D : ℕ) (g : ℚ) := min (D-1) (Enumerate.dyadic g + 1)

theorem power_test (D a j : ℕ) (g w : ℚ) (hw : 1 < w) :
    g < w * 2^a * (j:ℚ)^degree D g ↔ g < w * 2^a * (j:ℚ)^(D-1) := by
  unfold degree
  by_cases he : D-1 ≤ Enumerate.dyadic g + 1
  · rw [min_eq_left he]
  rw [min_eq_right (by omega : Enumerate.dyadic g + 1 ≤ D-1)]
  by_cases hj : j < 2
  · rcases (by omega : j = 0 ∨ j = 1) with rfl|rfl
    · simp [zero_pow (by omega : D-1 ≠ 0)]
    simp
  have hc : g ≤ (2:ℚ)^Enumerate.dyadic g := by
    exact (Nat.le_ceil g).trans (by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈g⌉₊)
  have hu (k : ℕ) (hk : Enumerate.dyadic g < k) :
      g < w * 2^a * (j:ℚ)^k := by
    have h₁ : (2:ℚ) ≤ j := by exact_mod_cast not_lt.mp hj
    have h₂ : (1:ℚ) ≤ w * 2^a :=
      one_le_mul_of_one_le_of_one_le hw.le (one_le_pow₀ (by norm_num))
    exact (hc.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) hk)).trans_le
      ((pow_le_pow_left₀ (by norm_num) h₁ k).trans
        (le_mul_of_one_le_left (by positivity) h₂))
  exact iff_of_true (hu _ (by omega)) (hu _ (by omega))

end IntervalSums.Anchor.Subdivision.Slice.Rational
