/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCompare
public import IntervalSums.MachineBatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing signed path scores without losing the incumbent

At an update, the right stack holds an incumbent score and a witness.
The decision must leave both untouched. We duplicate the score, form
the competing score by canonical addition and compare the two. The
answer is one bit. Both stream suffixes are arbitrary.
-/

namespace IntervalSums.Machine.Path
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def twin (b : Bool) :=
  twice ⋄ swap ⋄ twice ⋄ swap ⋄ rev swap ⋄ single (.push b) ⋄ rev (single (.push b))

def clone := branch (twin false) (twin true)

theorem twin_run (b : Bool) (a d : Nat) (xs ys : Tape) :
    Runs (twin b) (12*size a + 10*size d + 24)
      (cons a (cons d xs)) ys (b :: cons a (cons d xs)) (b :: cons a (cons d ys)) := by
  have h := (duplicate a (cons d xs) ys).seq (SumProgram.flip a d xs (cons a ys))
  have g := h.seq (duplicate d (cons a xs) (cons a ys))
  have j := (g.seq (SumProgram.flip d a xs (cons d (cons a ys)))).seq
    (SumProgram.flip d a ys (cons a (cons d xs))).rev
  refine ((j.seq (emit b _ _)).seq (emit b _ _).rev).mono ?_
  omega

theorem clone_run (a : Rat) (xs ys : Tape) :
    Runs clone (12*(ratField a).length+30)
      (ratField a ++ xs) ys (ratField a ++ xs) (ratField a ++ ys) := by
  let b := decide (a.num < 0)
  have he : (if b then twin true else twin false) = twin b := by cases b <;> rfl
  have ht := twin_run b a.num.natAbs a.den xs ys
  rw [← he] at ht
  have h := choose b ht
  simp only [ratField, List.cons_append, List.append_assoc, List.length_cons, List.length_append]
  apply h.mono
  unfold size
  omega

def erase : Prog := ⟨_,Fields.fields Fields.skip,.sign⟩

theorem erase_run (a : Rat) (xs ys : Tape) :
    Runs erase ((ratField a).length + 3) (ratField a ++ xs) ys xs ys :=
  ⟨_,Nat.le_refl _,Fields.Phase.done,Fields.skip_rat a xs ys⟩

def less : Prog := ⟨_,Compare.machine,.start⟩

theorem less_run (a b : Rat) (xs ys : Tape) :
    Runs less (Compare.time ((ratField a).length+(ratField b).length))
      (ratField a ++ (ratField b ++ xs)) ys xs (field (decide (a < b)).toNat ++ ys) := by
  obtain ⟨n,hn,h⟩ := Compare.run (Product.sign a) (Product.sign b) a.num.natAbs a.den
    b.num.natAbs b.den a.den_pos b.den_pos xs ys
  rw [Compare.value_rat,Compare.value_rat,List.append_assoc] at h
  rw [List.length_append] at hn
  exact ⟨_,(by omega : n ≤ 2*n).trans hn,Compare.State.done,h⟩

theorem compare_mono {s t : Nat} (h : s ≤ t) : Compare.time s ≤ Compare.time t := by
  have := Nat.mul_le_mul h (Nat.mul_le_mul_left 3 h)
  simp only [Compare.time, Product.time, Arithmetic.time]
  omega

def arithTime (s : Nat) :=
  20*s + 100 + Canonical.stackTime .add (12*s+9) + Canonical.stackTime .mul (12*s+9) +
    Compare.time (12*s+9)

theorem arith_mono {s t : Nat} (h : s ≤ t) : arithTime s ≤ arithTime t := by
  have e : 12*s+9 ≤ 12*t+9 := by omega
  have := Canonical.stackTime_mono .add e
  have := Canonical.stackTime_mono .mul e
  have := compare_mono e
  unfold arithTime
  omega

def test := rev clone ⋄ Canonical.copy ⋄ Canonical.program .add ⋄ rev less ⋄ rev (single .pop) ⋄ rev (single .pop)

theorem test_run {s : Nat} (a x y : Rat) (xs ys : Tape)
    (ha : (ratField a).length ≤ s) (hx : (ratField x).length ≤ s)
    (hy : (ratField y).length ≤ s) :
    Runs test (arithTime s)
      (ratField x ++ (ratField y ++ xs)) (ratField a ++ ys)
      (decide (x+y < a) :: xs) (ratField a ++ ys) := by
  have hc := (clone_run a ys (ratField x ++ (ratField y ++ xs))).rev
  have hm := Canonical.copy_run a (ratField x ++ (ratField y ++ xs)) (ratField a ++ ys)
  have h₀ := hc.seq hm
  have hs := Canonical.run .add x y xs (ratField a ++ (ratField a ++ ys))
  rw [List.append_assoc,List.length_append,Canonical.eval] at hs
  have hl := (less_run (x+y) a (ratField a ++ ys) xs).rev
  have h := (h₀.seq hs).seq hl
  have e (b : Bool) : field b.toNat = [true,false,b] := by cases b <;> rfl
  rw [e,List.cons_append,List.cons_append,List.cons_append,List.nil_append] at h
  apply ((h.seq (SumProgram.drop true _ _).rev).seq (SumProgram.drop false _ _).rev).mono
  have hg := Dot.width_add x y
  have hu := Dot.encoded_upper (x+y)
  have hv := Dot.encoded_lower x
  have hw := Dot.encoded_lower y
  have := Canonical.stackTime_mono .add
    (show (ratField x).length+(ratField y).length ≤ 12*s+9 by omega)
  have := compare_mono (show (ratField (x+y)).length+(ratField a).length ≤ 12*s+9 by omega)
  unfold arithTime
  omega

end IntervalSums.Machine.Path
