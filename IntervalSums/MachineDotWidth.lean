/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCanonicalCore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width of a running rational dot product

Use the larger of the two unsigned widths of a reduced fraction. The
width of a product is at most the sum of the widths of its factors. A
sum costs at most one more bit. Hence reading an interleaved pair of
operands frees enough input bits to account for all growth of the
accumulator. No intermediate width parameter is required.
-/
namespace IntervalSums.Machine.Dot
open RationalSum

def width (x : Rat) := max (digits x.num.natAbs) (digits x.den)

theorem width_zero : width 0 = 1 := rfl

theorem encoded_lower (x : Rat) : width x + 1 ≤ (ratField x).length := by
  rw [length_ratField, width]
  omega

theorem encoded_upper (x : Rat) : (ratField x).length ≤ 4 * width x + 3 := by
  rw [length_ratField, width]
  omega

theorem digits_mono {a b : Nat} (h : a ≤ b) : digits a ≤ digits b :=
  digits_le (by unfold digits; omega) (Nat.lt_of_le_of_lt h Nat.lt_log2_self)

theorem width_fraction (s : Bool) (a b : Nat) (hb : 0 < b) :
    width (fraction s a b) ≤ max (digits a) (digits b) := by
  have he (v : Nat) : (signed s v).natAbs = v := by cases s <;> simp [signed]
  have hdiv : signed s a / (↑(Nat.gcd a b) : Int) = signed s (a / Nat.gcd a b) := by
    cases s <;> simp only [signed, Bool.false_eq_true, ↓reduceIte,
      Int.ofNat_eq_natCast, Int.natCast_ediv]
    exact Int.neg_ediv_of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
  rw [width, fraction, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt hb),
    Rat.num_normalize, Rat.den_normalize, he, hdiv, he]
  have hp := digits_mono (Nat.div_le_self a (Nat.gcd a b))
  have hq := digits_mono (Nat.div_le_self b (Nat.gcd a b))
  omega

theorem width_eval (op : Canonical.Kind) (x y : Rat) :
    width (Canonical.eval op x y) ≤
      max (digits (Canonical.magnitude op (Product.sign x) (Product.sign y)
        x.num.natAbs x.den y.num.natAbs y.den)) (digits (x.den * y.den)) := by
  have e := Canonical.value_result op (Product.sign x) (Product.sign y)
    x.num.natAbs x.den y.num.natAbs y.den x.den_pos y.den_pos
  rw [fraction_rat, fraction_rat] at e
  rw [← e]
  exact width_fraction _ _ _ (Nat.mul_pos x.den_pos y.den_pos)

theorem width_mul (x y : Rat) : width (x*y) ≤ width x + width y := by
  apply Nat.le_trans (width_eval .mul x y)
  rw [Canonical.magnitude, width, width]
  have hn := Product.digits_mul x.num.natAbs y.num.natAbs
  have hd := Product.digits_mul x.den y.den
  omega

theorem width_add (x y : Rat) : width (x+y) ≤ width x + width y + 1 := by
  apply Nat.le_trans (width_eval .add x y)
  rw [Canonical.magnitude, width, width]
  have h₁ := Product.digits_mul x.num.natAbs y.den
  have h₂ := Product.digits_mul x.den y.num.natAbs
  have hd := Product.digits_mul x.den y.den
  have hm := digits_mag (Product.sign x) (Product.sign y)
    (x.num.natAbs * y.den) (x.den * y.num.natAbs)
  omega

theorem growth (a x y : Rat) :
    width (x*y + a) ≤ width a + (ratField x ++ ratField y).length := by
  have h := width_add (x*y) a
  have hx := encoded_lower x
  have hy := encoded_lower y
  have hxy := width_mul x y
  rw [List.length_append]
  omega

abbrev Pair := Rat × Rat

/-- This is the existing list codec with a product of two rational fields. -/
def body (pairs : List Pair) : Tape :=
  pairs.flatMap fun p => ratField p.1 ++ ratField p.2

def input (pairs : List Pair) := unary pairs.length ++ body pairs

theorem input_codec (pairs : List Pair) :
    input pairs = (Codec.rat.prod Codec.rat).list.encode pairs := rfl

theorem length_input (pairs : List Pair) :
    (input pairs).length = pairs.length + 1 + (body pairs).length := by
  rw [input, List.length_append, length_unary]

def dot (pairs : List Pair) : Rat := (pairs.map fun p => p.1*p.2).sum

def step (a : Rat) (p : Pair) : Rat := p.1*p.2 + a

theorem fold_eq (pairs : List Pair) (a : Rat) :
    pairs.foldl step a = dot pairs + a := by
  induction pairs generalizing a with
  | nil => simp [dot, Rat.zero_add]
  | cons p ps ih =>
    rw [List.foldl_cons, ih, step, dot, dot, List.map_cons, List.sum_cons,
      Rat.add_comm (p.1*p.2) ((ps.map fun z => z.1*z.2).sum), Rat.add_assoc]

end IntervalSums.Machine.Dot
