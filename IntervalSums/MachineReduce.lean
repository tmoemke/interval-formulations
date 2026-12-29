/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGcd
public import IntervalSums.MachineSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical signed fractions on four tapes

A zero numerator or denominator is handled separately, yielding the
canonical field of zero irrespective of the sign. Otherwise we compute
the gcd once, divide the two magnitudes by it, discard both remainders,
and restore the sign. The division and gcd routines and all intermediate
rearrangements operate on ordinary binary streams.
-/
namespace IntervalSums.Machine.Reduce
open Fields Multitape SumProgram RationalSum
local infixl:60 " ⋄ " => SumProgram.seq

theorem canonical {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s : Bool) :
    ratField (fraction s a b) = operand s (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  have hp := Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  have he : (signed s a).natAbs = a := by cases s <;> simp [signed]
  have hdiv : signed s a / (↑(Nat.gcd a b) : Int) = signed s (a / Nat.gcd a b) := by
    cases s <;> simp only [signed, Bool.false_eq_true, ↓reduceIte,
      Int.ofNat_eq_natCast, Int.natCast_ediv]
    exact Int.neg_ediv_of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
  rw [ratField, fraction, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt hb),
    Rat.num_normalize, Rat.den_normalize, he, hdiv]
  generalize a / Nat.gcd a b = u at hp ⊢
  cases s <;> simp [signed, operand, Product.operand, hp]

/- A zero field is exactly 100. In that case the last zero is left
as the branch bit. Otherwise restore the field and prepend a one. -/
namespace Test

inductive State where
  | start | second | third | first | positive | done
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [start, second, third, first, positive, done]
  complete s := by cases s <;> decide
  instruction q h :=
    match q with
    | .start => some (second, ⟨.pop,.stay,.stay,.stay⟩)
    | .second => h.src.map fun b => if b then (first, Arithmetic.idle)
        else (third, ⟨.pop,.stay,.stay,.stay⟩)
    | .third => h.src.map fun b => if b then (first, ⟨.push false,.stay,.stay,.stay⟩)
        else (done, Arithmetic.idle)
    | .first => some (positive, ⟨.push true,.stay,.stay,.stay⟩)
    | .positive => some (done, ⟨.push true,.stay,.stay,.stay⟩)
    | .done => none

def check : Prog := ⟨State, machine, start⟩

theorem zero (xs ys : Tape) :
    Runs check 5 (cons 0 xs) ys (false :: xs) ys := ⟨3, by decide, done, rfl, rfl⟩

theorem pos {a : Nat} (ha : 0 < a) (xs ys : Tape) :
    Runs check 5 (cons a xs) ys (true :: cons a xs) ys := by
  cases h : a.log2 with
  | zero =>
    have hu := Nat.lt_log2_self (n := a)
    rw [h] at hu
    change a < 2 at hu
    rw [show a = 1 by omega]
    exact ⟨5, by decide, done, rfl, rfl⟩
  | succ k =>
    unfold cons field unary digits
    rw [h, List.replicate_succ, List.replicate_succ]
    exact ⟨4, by decide, done, rfl, rfl⟩

end Test

def gcd : Prog := ⟨Gcd.State, Gcd.machine, Gcd.start⟩

theorem gcd_run {l : Nat} (a b : Nat) (xs ys : Tape) (h : size a + size b ≤ l) :
    Runs gcd (Gcd.time l) (cons a (cons b xs)) ys xs (cons (Nat.gcd a b) ys) := by
  obtain ⟨t, ht, v⟩ := Gcd.run a b xs ys
  rw [List.length_append] at ht
  rw [List.append_assoc] at v
  have hm := Gcd.time_mono h
  unfold size at hm
  exact ⟨t, by omega, Gcd.done, v⟩

/-- At the first division the input starts with a,g and the output
with b,g. This lets us divide b from the other side. Both quotients
are then in the required order, separated only by the remainders. -/
def reduce (s : Bool) : Prog :=
  pair ⋄ gcd ⋄ rev twice ⋄ swap ⋄ push ⋄ swap ⋄ rev Gcd.divide ⋄ push ⋄
    GcdStep.discard ⋄ Gcd.divide ⋄ rev swap ⋄ rev GcdStep.discard ⋄ single (.push s)

def reduceTime (l : Nat) := Gcd.time l + 2 * DivisionApply.time l + 42*l + 80

theorem reduce_run {l a b : Nat} (ha : 0 < a) (hb : 0 < b) (s : Bool) (xs ys : Tape)
    (h : size a + size b ≤ l) :
    Runs (reduce s) (reduceTime l) (cons b (cons a xs)) ys xs
      (ratField (fraction s a b) ++ ys) := by
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : size g ≤ size a := GcdLoop.size_mono (Nat.gcd_le_left b ha)
  have hgb : size g ≤ size b := GcdLoop.size_mono (Nat.gcd_le_right a hb)
  have hu : size u ≤ size a := GcdLoop.size_mono (Nat.div_le_self _ _)
  have hv : size v ≤ size b := GcdLoop.size_mono (Nat.div_le_self _ _)
  have h₁ := pair_run b a xs ys (l := l) (by omega)
  have h₂ := gcd_run b a (cons b (cons a xs)) ys (l := l) (by omega)
  rw [Nat.gcd_comm] at h₂
  have h₃ := (duplicate g ys (cons b (cons a xs))).rev
  have h₄ := flip g b (cons a xs) (cons g ys)
  have h₅ := move b (cons g (cons a xs)) (cons g ys)
  have h₆ := flip g a xs (cons b (cons g ys))
  have p := ((((h₁.seq h₂).seq h₃).seq h₄).seq h₅).seq h₆
  have h₇ := (Gcd.division l b g hg (by omega) ys (cons a (cons g xs))).rev
  have h₈ := move v (cons (b%g) (cons a (cons g xs))) ys
  have h₉ := GcdStep.drop_field (b%g) (cons a (cons g xs)) (cons v ys)
  have h₁₀ := Gcd.division l a g hg (by omega) xs (cons v ys)
  have h₁₁ := (flip u (a%g) (cons v ys) xs).rev
  have h₁₂ := (GcdStep.drop_field (a%g) (cons u (cons v ys)) xs).rev
  have q := ((((((p.seq h₇).seq h₈).seq h₉).seq h₁₀).seq h₁₁).seq h₁₂).seq
    (emit s xs (cons u (cons v ys)))
  rw [canonical ha hb, operand, Product.operand, List.cons_append, List.append_assoc]
  have ha' : size (a%g) ≤ size a := GcdLoop.size_mono (Nat.mod_le _ _)
  have hb' : size (b%g) ≤ size b := GcdLoop.size_mono (Nat.mod_le _ _)
  exact q.mono (by unfold reduceTime; omega)

/-- Once a zero has been seen the other field is discarded. Emit the
seven bits of the canonical zero, starting with the denominator. -/
def zero : Prog :=
  GcdStep.discard ⋄ single (.push true) ⋄ single (.push false) ⋄ single (.push true) ⋄
    single (.push false) ⋄ single (.push false) ⋄ single (.push true) ⋄ single (.push false)

theorem zero_run (a : Nat) (xs ys : Tape) :
    Runs zero (size a + 16) (cons a xs) ys xs (ratField 0 ++ ys) := by
  have p := GcdStep.drop_field a xs ys
  have q := ((p.seq (emit true xs _)).seq (emit false xs _)).seq (emit true xs _)
  have r := ((q.seq (emit false xs _)).seq (emit false xs _)).seq (emit true xs _)
  exact r.seq (emit false xs _)

def denominator (s : Bool) := Test.check ⋄ branch zero (reduce s)

def numerator (s : Bool) := Test.check ⋄ branch zero (swap ⋄ denominator s)

def program := branch (numerator false) (numerator true)

def stackTime (l : Nat) := reduceTime l + 4*l + 20

theorem stackTime_mono {l k : Nat} (h : l ≤ k) : stackTime l ≤ stackTime k := by
  have := Gcd.time_mono h
  have := DivisionApply.time_mono h
  unfold stackTime reduceTime
  omega

theorem denominator_run {l a : Nat} (ha : 0 < a) (b : Nat) (s : Bool) (xs ys : Tape)
    (h : size a + size b ≤ l) :
    Runs (denominator s) (reduceTime l+7) (cons b (cons a xs)) ys xs
      (ratField (fraction s a b) ++ ys) := by
  by_cases hb : b = 0
  · subst b
    rw [fraction, Int.natCast_zero, Rat.divInt_zero]
    have p := choose (p := zero) (q := reduce s) false (zero_run a xs ys)
    exact ((Test.zero (cons a xs) ys).seq p).mono (by unfold reduceTime; omega)
  · have hb' := Nat.pos_of_ne_zero hb
    have p := choose (p := zero) (q := reduce s) true (reduce_run ha hb' s xs ys h)
    exact ((Test.pos hb' (cons a xs) ys).seq p).mono (by omega)

theorem numerator_run {l : Nat} (a b : Nat) (s : Bool) (xs ys : Tape)
    (h : size a + size b ≤ l) :
    Runs (numerator s) (reduceTime l+4*l+19) (cons a (cons b xs)) ys xs
      (ratField (fraction s a b) ++ ys) := by
  by_cases ha : a = 0
  · subst a
    rw [fraction, show signed s 0 = 0 by cases s <;> rfl, Rat.zero_divInt]
    have p := choose (p := zero) (q := swap ⋄ denominator s) false (zero_run b xs ys)
    exact ((Test.zero (cons b xs) ys).seq p).mono (by unfold reduceTime; omega)
  · have ha' := Nat.pos_of_ne_zero ha
    have q := (flip a b xs ys).seq (denominator_run ha' b s xs ys h)
    have p := choose (p := zero) (q := swap ⋄ denominator s) true q
    exact ((Test.pos ha' (cons b xs) ys).seq p).mono (by omega)

/-- Reduction accepts both encodings of zero and agrees with Rat.divInt
even on denominator zero. Neither stream suffix is charged. -/
theorem run (s : Bool) (a b : Nat) (xs ys : Tape) :
    Runs program (stackTime (operand s a b).length) (operand s a b ++ xs) ys xs
      (ratField (fraction s a b) ++ ys) := by
  let l := (operand s a b).length
  have h : size a + size b ≤ l := by
    simp only [size, l, operand, Product.operand, List.length_append, List.length_cons]
    omega
  have q : Runs (if s then numerator true else numerator false) (reduceTime l+4*l+19)
      (cons a (cons b xs)) ys xs (ratField (fraction s a b) ++ ys) := by
    cases s <;> exact numerator_run a b _ xs ys h
  rw [operand, Product.operand, List.cons_append, List.append_assoc]
  exact choose s q

def time (l : Nat) := 2 * stackTime l

theorem time_eq (l : Nat) :
    time l = 84*l^3 + 440*l^2 + 1028*l + 720 := by
  unfold time stackTime reduceTime
  rw [Gcd.time_eq]
  unfold DivisionApply.time Division.time
  rw [show l * (3*l) = 3*l^2 by rw [Nat.pow_two,Nat.mul_left_comm]]
  omega

theorem tapes (s : Bool) (a b : Nat) (xs ys : Tape) :
    ∃ k ≤ time (operand s a b).length, ∃ q, (compile program.machine).Halts k
      (setup (program.start, streams (operand s a b ++ xs) ys))
      (setup (q, streams xs (ratField (fraction s a b) ++ ys))) :=
  (run s a b xs ys).tapes

theorem computes (s : Bool) (a b : Nat) :
    let l := (operand s a b).length
    let tm := compile program.machine
    let input := setup (program.start, streams (operand s a b) [])
    ∃ k ≤ time l, ∃ q, tm.Halts k input
      (setup (q, streams [] (ratField (fraction s a b)))) ∧
      ∀ i ≤ k, ∀ z, tm.run i input = some z → space z.2 ≤ l + 4*time l + 4 := by
  intro l tm input
  obtain ⟨k, hk, q, hv⟩ := tapes s a b [] []
  rw [List.append_nil, List.append_nil] at hv
  refine ⟨k, hk, q, hv, ?_⟩
  intro i hi z hz
  have hs := tm.run_space hz
  simp only [input, streams, setup, space, layout, span_strip, List.length_nil] at hs
  unfold space l
  omega

end IntervalSums.Machine.Reduce
