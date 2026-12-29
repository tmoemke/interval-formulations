/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpansionSpec
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting inequalities for the expanding triple system

All estimates use natural numbers, so the union bound requires neither
logarithms nor limiting arguments. Constants are chosen for convenience.
-/

namespace IntervalSums.Lower.Expansion
open Finset

/-- An elementary replacement for the usual binomial estimate with Euler's
constant. The middle binomial coefficient gives the needed factorial bound. -/
theorem choose_scaled (n k : ℕ) : n.choose k * k ^ k ≤ (4 * n) ^ k := by
  have h : k ^ k ≤ k.factorial * 4 ^ k := by
    calc
      _ ≤ (2 * k + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = k.factorial * (2 * k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ k.factorial * 2 ^ (2 * k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [pow_mul]; rfl
  calc
    _ ≤ n.choose k * (k.factorial * 4 ^ k) := Nat.mul_le_mul_left _ h
    _ = 4 ^ k * n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ 4 ^ k * n ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow ..).symm

theorem triple_lower {n : ℕ} (hn : 6 ≤ n) : n ^ 3 ≤ 48 * n.choose 3 := by
  calc
    _ ≤ (2 * (n + 1 - 3)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 3 * (n + 1 - 3) ^ 3 := mul_pow ..
    _ ≤ 2 ^ 3 * n.descFactorial 3 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc]; rfl

/-- We only need a positive absolute fraction, so a coarse reciprocal suffices. -/
def D : ℕ := (48 * 65536) ^ 4

theorem D_pos : 0 < D := by unfold D; positivity

theorem scaled_small {n s d : ℕ} (h : D * s ≤ n) (hd : s ≤ 4 * d) :
    (48 * 65536) ^ s * s ^ d ≤ n ^ d := by
  calc
    _ ≤ (48 * 65536) ^ (4 * d) * s ^ d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
    _ = (D * s) ^ d := by rw [pow_mul, mul_pow D s]; rfl
    _ ≤ _ := Nat.pow_le_pow_left h _

theorem first_estimate {n s a : ℕ} (hsa : s ≤ a) (ha : a ≤ 2 * s) :
    s ^ (s + a) * (2 ^ s * (64 * n).choose s * n.choose a * (a.choose 3) ^ s) ≤
      65536 ^ s * n ^ (s + a) * s ^ (3 * s) := by
  have h₁ := choose_scaled (64 * n) s
  have h₂ : n.choose a * s ^ a ≤ (4 * n) ^ a :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsa a)).trans (choose_scaled n a)
  have h₃ : (a.choose 3) ^ s ≤ ((2 * s) ^ 3) ^ s :=
    Nat.pow_le_pow_left ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ha _)) _
  calc
    _ = 2 ^ s * ((64 * n).choose s * s ^ s) * (n.choose a * s ^ a) * (a.choose 3) ^ s := by
      rw [pow_add]
      ring
    _ ≤ 2 ^ s * (4 * (64 * n)) ^ s * (4 * n) ^ a * ((2 * s) ^ 3) ^ s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂) h₃
    _ = (2 * 4 * 64 * 2 ^ 3) ^ s * 4 ^ a * n ^ (s + a) * s ^ (3 * s) := by
      simp only [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ (2 * 4 * 64 * 2 ^ 3) ^ s * 4 ^ (2 * s) * n ^ (s + a) * s ^ (3 * s) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)))
    _ = _ := by rw [pow_mul 4, ← mul_pow]; rfl

/-- For a fixed number of equations, count all choices of the equations
and their containing vertex set. The result is at most a geometric fraction
of the number of unrestricted triple lists. -/
theorem bad_bound {n s : ℕ} (hn : 6 ≤ n) (hs : 0 < s) (h : D * s ≤ n) :
    let a := 7 * s / 4
    2 ^ s * (64 * n).choose s * n.choose a * (a.choose 3) ^ s ≤ (n.choose 3) ^ s := by
  intro a
  let d := 3 * s - (s + a)
  have hsa : s ≤ a := by unfold a; omega
  have ha : a ≤ 2 * s := by unfold a; omega
  have hd : s ≤ 4 * d := by unfold d a; omega
  have he : s + a + d = 3 * s := by unfold d; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 48 ^ s * s ^ (s + a) by positivity)
  rw [mul_assoc]
  calc
    _ ≤ 48 ^ s * (65536 ^ s * n ^ (s + a) * s ^ (3 * s)) :=
      Nat.mul_le_mul_left _ (first_estimate hsa ha)
    _ = s ^ (s + a) * n ^ (s + a) * ((48 * 65536) ^ s * s ^ d) := by
      rw [← he, pow_add s (s+a), mul_pow]
      ring
    _ ≤ s ^ (s + a) * n ^ (s + a) * n ^ d := Nat.mul_le_mul_left _ (scaled_small h hd)
    _ = s ^ (s + a) * (n ^ 3) ^ s := by rw [mul_assoc, ← pow_add, he, pow_mul]
    _ ≤ s ^ (s + a) * (48 * n.choose 3) ^ s :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (triple_lower hn) _)
    _ = _ := by rw [mul_pow]; ring

/-- A finite geometric union bound in integral form. -/
theorem geometric {f : ℕ → ℕ} {m q : ℕ} (hq : 0 < q)
    (h : ∀ i < m, 2 ^ (i + 1) * f i ≤ q) : ∑ i ∈ range m, f i < q := by
  suffices hh : 2 ^ m * (∑ i ∈ range m, f i) + q ≤ 2 ^ m * q by
    exact Nat.lt_of_mul_lt_mul_left ((Nat.lt_add_of_pos_right hq).trans_le hh)
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h m (by omega)
    rw [sum_range_succ, mul_add, pow_succ]
    rw [pow_succ] at h₂
    linarith

end IntervalSums.Lower.Expansion
