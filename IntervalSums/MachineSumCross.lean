/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common denominators on the two field streams

After exposing the two signs, the input starts with c,d and the output
with b,a. A copy of b pays for the product bc and a copy of d for bd.
The remaining d and a form ad. We finish with ad,bc on the input stream
and bd on the output stream. The comparison pass below makes copies of
the two cross products before consuming them.
-/

namespace IntervalSums.Machine.SumProgram
open Fields
local infixl:60 " ⋄ " => seq

def cross : Prog :=
  rev twice ⋄ arith .mul ⋄ rev push ⋄ swap ⋄ twice ⋄ rev (arith .mul) ⋄
    push ⋄ rev swap ⋄ push ⋄ rev (arith .mul)

def crossTime (l : Nat) := 3 * charge l + 30*l + 40

theorem cross_run {l : Nat} (a b c d : Nat) (xs ys : Tape)
    (h : size a + size b + size c + size d ≤ l) :
    Runs cross (crossTime l)
      (cons c (cons d xs)) (cons b (cons a ys))
      (cons (a*d) (cons (b*c) xs)) (cons (b*d) ys) := by
  let x := cons (b*c) xs
  let y := cons a ys
  have g₁ := (duplicate b y (cons c (cons d xs))).rev
  have g₂ := pay .mul b c (cons d xs) (cons b y) (l := l) (by omega)
  have g₃ := (move (b*c) (cons b y) (cons d xs)).rev
  have g₄ := flip (b*c) d xs (cons b y)
  have g₅ := duplicate d x (cons b y)
  have g₆ := (pay .mul d b y (cons d x) (l := l) (by omega)).rev
  have g₇ := move (d*b) (cons d x) y
  have g₈ := (flip (d*b) a ys (cons d x)).rev
  have g₉ := move d x (cons a (cons (d*b) ys))
  have g₁₀ := (pay .mul d a (cons (d*b) ys) x (l := l) (by omega)).rev
  have p := ((((g₁.seq g₂).seq g₃).seq g₄).seq g₅).seq g₆
  have q := (((p.seq g₇).seq g₈).seq g₉).seq g₁₀
  rw [Nat.mul_comm a d, Nat.mul_comm b d]
  apply q.mono
  have hx := Product.field_mul b c
  have hy := Product.field_mul d b
  unfold crossTime size
  unfold size at h
  omega

def pair : Prog := push ⋄ twice ⋄ rev push ⋄ rev twice ⋄ swap ⋄ rev push

theorem pair_run {l : Nat} (x y : Nat) (xs ys : Tape) (h : size x + size y ≤ l) :
    Runs pair (16*l+25) (cons x (cons y xs)) ys
      (cons x (cons y (cons x (cons y xs)))) ys := by
  let z := cons y xs
  let w := cons x ys
  have g₁ := move x z ys
  have g₂ := duplicate y xs w
  have g₃ := (move y w z).rev
  have g₄ := (duplicate x ys (cons y z)).rev
  have g₅ := flip x y z w
  have g₆ := (move x ys (cons y (cons x z))).rev
  exact (((((g₁.seq g₂).seq g₃).seq g₄).seq g₅).seq g₆).mono (by omega)

def test (p q : Prog) : Prog :=
  single .pop ⋄ single .pop ⋄ rev (branch (rev p) (rev q))

theorem test_run {n : Nat} {p q : Prog} {x y u v : Tape} (b : Bool)
    (h : Runs (if b then q else p) n x y u v) :
    Runs (test p q) (n+5) x (cons b.toNat y) u v := by
  have h' : Runs (if b then rev q else rev p) n y x v u := by
    cases b <;> exact h.rev
  have a := (drop true x (false :: b :: y)).seq (drop false x (b :: y))
  have e : cons b.toNat y = true :: false :: b :: y := by cases b <;> rfl
  rw [e]
  exact (a.seq (choose b h').rev).mono (by omega)

def sign (s t : Bool) (x y : Nat) := if x < y then t else s

def mag (s t : Bool) (x y : Nat) :=
  if s = t then x+y else if x < y then y-x else x-y

def same (s : Bool) := arith .add ⋄ single (.push s)
def subtract (s : Bool) := arith (.sub false) ⋄ single (.push s)

def combine (s t : Bool) : Prog :=
  if s = t then same s else
  pair ⋄ arith (.sub true) ⋄ test (subtract s) (swap ⋄ subtract t)

def combineTime (l : Nat) := 2 * charge l + 24*l + 50

theorem subtract_run {l : Nat} (s : Bool) (x y : Nat) (xs ys : Tape) (h : size x + size y ≤ l) :
    Runs (subtract s) (charge l + 2) (cons x (cons y xs)) ys xs (s :: cons (x-y) ys) :=
  (pay (.sub false) x y xs ys h).seq (emit s xs _)

theorem combine_run {l : Nat} (s t : Bool) (x y : Nat) (xs ys : Tape)
    (h : size x + size y ≤ l) :
    Runs (combine s t) (combineTime l) (cons x (cons y xs)) ys xs
      (sign s t x y :: cons (mag s t x y) ys) := by
  unfold combine combineTime
  by_cases e : s = t
  · subst t
    simp only [↓reduceIte, sign, ite_self, mag]
    exact ((pay .add x y xs ys h).seq (emit s xs _)).mono (by omega)
  rw [if_neg e]
  have g₁ := pair_run x y xs ys h
  have g₂ := pay (.sub true) x y (cons x (cons y xs)) ys h
  have g₃ : Runs (if decide (x < y) then swap ⋄ subtract t else subtract s)
      (charge l + 6*l + 10) (cons x (cons y xs)) ys xs
      (sign s t x y :: cons (mag s t x y) ys) := by
    by_cases hxy : x < y
    · simp only [sign, mag, e, hxy, decide_true, ↓reduceIte]
      exact ((flip x y xs ys).seq
        (subtract_run t y x xs ys (l := l) (by omega))).mono (by omega)
    simp only [sign, mag, e, hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (subtract_run s x y xs ys h).mono (by omega)
  exact ((g₁.seq g₂).seq (test_run (decide (x < y)) g₃)).mono (by omega)

end IntervalSums.Machine.SumProgram
