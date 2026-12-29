/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperParameters
public import IntervalSums.RationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing both branches by exact rational arithmetic

No comparison between a rational exponent and a real logarithm is
needed. The weighted case is used only if the physical length test
fails. For the other decision, rounding the moment up to an integer
can move the switch slightly, which still gives the same rate.
-/
namespace IntervalSums.Signed.Gram.Parameters
open Lower Mixed Upper

inductive Power
  | one
  | finite (p : ℚ) (hp : 1 < p)
  | infty

noncomputable def Power.real : Power → Exponent
  | .one => .one
  | .finite p h => .finite p (by exact_mod_cast h)
  | .infty => .infty

def depth (a : ℕ) (Q : ℚ) := a + Enumerate.dyadic Q

def order (p : Power) (n : ℕ) (Q : ℚ) :=
  let l := Enumerate.dyadic (1 + n/Q)
  max 2 (match p with
    | .one => min 1 l
    | .finite u _ => min ⌈u⌉₊ l
    | .infty => l)

def useLocal (p : Power) (n : ℕ) (Q : ℚ) :=
  decide (((order p n Q : ℕ) : ℚ)^2 ≤ Q)

def useMass (p : Power) (n : ℕ) (Q : ℚ) :=
  decide (2^(order p n Q) < (n:ℚ)/Q)

private theorem bits_eq (x : ℚ) (hx : 0 < x) :
    Enumerate.dyadic x = ⌈logTwo (x:ℝ)⌉₊ := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  apply Nat.le_antisymm
  · have he : (x:ℝ) ≤ 2 ^ ⌈logTwo (x:ℝ)⌉₊ := by
      rw [← Real.rpow_natCast]
      exact (exp_log hp).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    rw [Enumerate.dyadic,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
    exact_mod_cast he
  rw [Nat.ceil_le]
  have hi : (x:ℝ) ≤ 2 ^ Enumerate.dyadic x := by
    rw [Enumerate.dyadic_eq]
    exact Grid.span_le_width _
  have hl := log_mono hp hi
  rw [log_pow,log_two,mul_one] at hl
  exact hl

variable (p : Power) (n : ℕ) {Q : ℚ}

theorem depth_eq (a : ℕ) (hQ : 0 < Q) : depth a Q = height a Q := by
  rw [depth,bits_eq Q hQ]
  rfl

theorem order_eq (hQ : 0 < Q) : order p n Q = moment p.real n Q := by
  have he (x y : ℝ) : ⌈min x y⌉₊ = min ⌈x⌉₊ ⌈y⌉₊ := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (Nat.ceil_mono h)]
    rw [min_eq_right h,min_eq_right (Nat.ceil_mono h)]
  unfold order
  rw [bits_eq _ (by positivity)]
  cases p <;> simp [Power.real,moment,beta,he,Scale.Rational.ceil_cast]

theorem mass_spec (hQ : 0 < Q) {m : ℕ} (hm : (Q:ℝ) ≤ 2^m) :
    (useMass p n Q = true ∧ Anchor.AtMost (moment p.real n Q) p.real) ∨
    (useMass p n Q = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^(moment p.real n Q)) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  rw [useMass,order_eq p n hQ]
  by_cases h : (2:ℚ)^(moment p.real n Q) < (n:ℚ)/Q
  · have hh : (2:ℝ)^(moment p.real n Q) < (n:ℝ)/(Q:ℝ) := by exact_mod_cast h
    exact .inl ⟨decide_eq_true h,(parameter_split p.real n hp).resolve_right (not_le.mpr hh)⟩
  have hh : (n:ℝ)/(Q:ℝ) ≤ 2^(moment p.real n Q) := by exact_mod_cast le_of_not_gt h
  exact .inr ⟨decide_eq_false h,(div_le_div_of_nonneg_left (Nat.cast_nonneg n) hp hm).trans hh⟩

end IntervalSums.Signed.Gram.Parameters

