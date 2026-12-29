/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact addition of signed rational fields

The two denominators need only be positive. In particular the output
can be used as an operand of the same machine again without reduction.
The two cross products are combined according to their signs. Opposite
signs require a comparison to choose the order of subtraction. The sign
of a zero numerator is immaterial to the reader.

The bound includes reading, rearranging and writing the fields. Both
stream suffixes are arbitrary and both work tapes end blank.
-/

namespace IntervalSums.Machine.RationalSum
open Fields Multitape SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def operand := Product.operand

/-- Value of a signed magnitude with either encoding of zero. -/
def signed (s : Bool) (a : Nat) : Int := if s then -Int.ofNat a else Int.ofNat a

def fraction (s : Bool) (a b : Nat) := Rat.divInt (signed s a) (b : Int)

def result (s t : Bool) (a b c d : Nat) :=
  operand (sign s t (a*d) (b*c)) (mag s t (a*d) (b*c)) (b*d)

theorem read_operand (s : Bool) (a b : Nat) (ys : Tape) :
    readRat (operand s a b ++ ys) = (fraction s a b, ys) := by
  simp only [operand, Product.operand, List.cons_append, List.append_assoc, readRat,
    List.tail_cons, List.headD_cons, read_field, signed, fraction]

theorem signed_sum (s t : Bool) (x y : Nat) :
    signed (sign s t x y) (mag s t x y) = signed s x + signed t y := by
  by_cases h : x < y <;> cases s <;> cases t <;>
    simp [signed, sign, mag, h] <;> omega

theorem signed_mul (s : Bool) (x y : Nat) :
    signed s (x*y) = signed s x * (y : Int) := by
  cases s <;> simp [signed, Int.natCast_mul, Int.neg_mul]

theorem read_result (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (ys : Tape) :
    readRat (result s t a b c d ++ ys) = (fraction s a b + fraction t c d, ys) := by
  rw [result, read_operand, fraction, fraction, fraction, signed_sum, signed_mul,
    Nat.mul_comm b c, signed_mul, Int.natCast_mul, Rat.divInt_add_divInt]
  · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hb)
  · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)

def finish (s t : Bool) := cross ⋄ combine s t

def after (s : Bool) :=
  push ⋄ push ⋄ branch (finish s false) (finish s true)

def program := branch (after false) (after true)

def stackTime (l : Nat) := crossTime l + combineTime l + 2*l + 10

theorem finish_run {l : Nat} (s t : Bool) (a b c d : Nat) (xs ys : Tape)
    (h : size a + size b + size c + size d ≤ l) :
    Runs (finish s t) (crossTime l + 1 + combineTime l)
      (cons c (cons d xs)) (cons b (cons a ys)) xs (result s t a b c d ++ ys) := by
  have ha := Product.field_mul a d
  have hc := Product.field_mul b c
  have hxy : size (a*d) + size (b*c) ≤ l := by
    unfold size at h ⊢
    omega
  rw [result, operand, Product.operand, List.cons_append, List.append_assoc]
  exact (cross_run a b c d xs ys h).seq (combine_run s t _ _ xs (cons (b*d) ys) hxy)

theorem run (s t : Bool) (a b c d : Nat) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    Runs program (stackTime l)
      (operand s a b ++ operand t c d ++ xs) ys xs (result s t a b c d ++ ys) := by
  intro l
  let z := result s t a b c d ++ ys
  have h : size a + size b + size c + size d ≤ l := by
    simp only [size, l, operand, Product.operand, List.length_append, List.length_cons]
    omega
  have h₀ : Runs (if t then finish s true else finish s false)
      (crossTime l + 1 + combineTime l) (cons c (cons d xs)) (cons b (cons a ys)) xs z := by
    cases t <;> exact finish_run s _ a b c d xs ys h
  have h₁ := choose t h₀
  let rest := t :: cons c (cons d xs)
  have h₂ := (move a (cons b rest) ys).seq (move b rest (cons a ys))
  have h₃ : Runs (if s then after true else after false)
      (2*size a+2+1+(2*size b+2)+1+(crossTime l+1+combineTime l+1))
      (cons a (cons b rest)) ys xs z := by
    have hh := h₂.seq h₁
    cases s <;> exact hh
  simp only [operand, Product.operand, List.cons_append, List.append_assoc]
  exact (choose s h₃).mono (by unfold stackTime; omega)

/-- Tape transitions as a function of the bit length of the two operands. -/
def time (l : Nat) := 2 * stackTime l

theorem time_eq (l : Nat) : time l = 210*l^2 + 802*l + 1360 := by
  unfold time stackTime crossTime combineTime charge
  rw [Arithmetic.time, show l * (3*l) = 3*l^2 by rw [Nat.pow_two, Nat.mul_left_comm]]
  omega

theorem digits_mag (s t : Bool) (x y : Nat) :
    digits (mag s t x y) ≤ max (digits x) (digits y) + 1 := by
  let k := max (digits x) (digits y)
  have hx : x < 2 ^ k :=
    Nat.lt_of_lt_of_le (show x < 2 ^ digits x from Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have hy : y < 2 ^ k :=
    Nat.lt_of_lt_of_le (show y < 2 ^ digits y from Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  apply digits_le (by omega)
  change mag s t x y < 2 ^ (k+1)
  rw [Nat.pow_succ]
  unfold mag
  split
  · omega
  split <;> omega

/-- This bound counts only the result fields, independently of any saved
data. The denominator contributes at most the sum of its two input widths. -/
theorem length_result (s t : Bool) (a b c d : Nat) :
    (result s t a b c d).length ≤ 2 * (operand s a b ++ operand t c d).length := by
  have hn := digits_mag s t (a*d) (b*c)
  have ha := Product.digits_mul a d
  have hb := Product.digits_mul b d
  have hc := Product.digits_mul b c
  simp only [result, operand, Product.operand, List.length_append, List.length_cons, length_field]
  omega

theorem add (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    let out := result s t a b c d
    ∃ n ≤ time l, ∃ q, (compile program.machine).Halts n
      (setup (program.start, streams (operand s a b ++ operand t c d ++ xs) ys))
      (setup (q, streams xs (out ++ ys))) ∧
      readRat (out ++ ys) = (fraction s a b + fraction t c d, ys) ∧ 0 < b*d := by
  obtain ⟨n, hn, q, h⟩ := (run s t a b c d xs ys).tapes
  exact ⟨n, hn, q, h, read_result s t a b c d hb hd ys, Nat.mul_pos hb hd⟩

theorem fraction_rat (x : Rat) : fraction (Product.sign x) x.num.natAbs x.den = x := by
  have e : signed (Product.sign x) x.num.natAbs = x.num := by
    by_cases h : x.num < 0
    · simp [signed, Product.sign, h, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
    · simp [signed, Product.sign, h, Int.natAbs_of_nonneg (Int.le_of_not_gt h)]
  rw [fraction, e, Rat.num_divInt_den]

def sum (x y : Rat) :=
  result (Product.sign x) (Product.sign y) x.num.natAbs x.den y.num.natAbs y.den

theorem computes (x y : Rat) :
    let l := (ratField x ++ ratField y).length
    let tm := compile program.machine
    let input := setup (program.start, streams (ratField x ++ ratField y) [])
    ∃ n ≤ time l, ∃ q, tm.Halts n input (setup (q, streams [] (sum x y))) ∧
      readRat (sum x y) = (x+y, []) ∧
      ∀ k ≤ n, ∀ z, tm.run k input = some z → space z.2 ≤ l + 4*time l + 4 := by
  intro l tm input
  obtain ⟨n,hn,q,h,hr,_⟩ := add (Product.sign x) (Product.sign y)
    x.num.natAbs x.den y.num.natAbs y.den x.den_pos y.den_pos [] []
  rw [List.append_nil, List.append_nil] at h
  rw [List.append_nil, fraction_rat, fraction_rat] at hr
  refine ⟨n, hn, q, h, hr, ?_⟩
  intro k hk z hz
  have hs := tm.run_space hz
  simp only [input, streams, setup, space, layout, span_strip, List.length_nil] at hs
  unfold space l
  change n ≤ time (ratField x ++ ratField y).length at hn
  omega

end IntervalSums.Machine.RationalSum
