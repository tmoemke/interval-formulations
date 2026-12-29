/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCanonicalCore
public import IntervalSums.MachineReduce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical signed arithmetic on four tapes

Each operation consumes two signed fractions. It writes one reduced
rational with a positive denominator and a unique representation of zero.
The bound includes the arithmetic, gcd, exact divisions, moves and cleanup.
-/
namespace IntervalSums.Machine.Canonical
open Fields Multitape SumProgram
open RationalSum (operand fraction)

variable (op : Kind)

def program := compose op Reduce.program
def stackTime := allowance op Reduce.stackTime
def time (l : Nat) := 2 * stackTime op l

theorem fractions (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    Runs (program op) (stackTime op l)
      (operand s a b ++ operand t c d ++ xs) ys xs
      (ratField (eval op (fraction s a b) (fraction t c d)) ++ ys) :=
  compose_run op Reduce.program Reduce.stackTime Reduce.run Reduce.stackTime_mono
    s t a b c d hb hd xs ys

/-- Canonical operands can be chained without changing representations. -/
theorem run (x y : Rat) (xs ys : Tape) :
    let l := (ratField x ++ ratField y).length
    Runs (program op) (stackTime op l) (ratField x ++ ratField y ++ xs) ys xs
      (ratField (eval op x y) ++ ys) := by
  have h := fractions op (Product.sign x) (Product.sign y) x.num.natAbs x.den
    y.num.natAbs y.den x.den_pos y.den_pos xs ys
  rw [RationalSum.fraction_rat,RationalSum.fraction_rat] at h
  exact h

theorem stackTime_mono {s t : Nat} (h : s ≤ t) : stackTime op s ≤ stackTime op t := by
  have hr : rawTime op s ≤ rawTime op t := by
    cases op with
    | add =>
      have hs := RationalSum.time_eq s
      have ht := RationalSum.time_eq t
      have := Nat.pow_le_pow_left h 2
      unfold RationalSum.time at hs ht
      rw [rawTime]
      omega
    | mul =>
      rw [rawTime]
      unfold Product.time
      rw [Arithmetic.time,Arithmetic.time]
      have := Nat.mul_le_mul h (Nat.mul_le_mul_left 3 h)
      omega
  have := Reduce.stackTime_mono (Nat.mul_le_mul_left 2 h)
  unfold stackTime allowance
  omega

theorem time_mono {s t : Nat} (h : s ≤ t) : time op s ≤ time op t :=
  Nat.mul_le_mul_left 2 (stackTime_mono op h)

theorem time_eq (l : Nat) :
    time op l =
      match op with
      | .add => 2016*l^3 + 5490*l^2 + 6970*l + 3530
      | .mul => 2016*l^3 + 5364*l^2 + 6464*l + 2742 := by
  have hr := Reduce.time_eq (2*l)
  rw [Nat.mul_pow,Nat.mul_pow,show 2^3 = 8 by decide,show 2^2 = 4 by decide] at hr
  unfold Reduce.time at hr
  unfold time stackTime allowance
  cases op with
  | add =>
    have h := RationalSum.time_eq l
    unfold RationalSum.time at h
    simp only [rawTime]
    omega
  | mul =>
    simp only [rawTime]
    unfold Product.time
    rw [Arithmetic.time, show l * (3*l) = 3*l^2 by rw [Nat.pow_two,Nat.mul_left_comm]]
    omega

theorem tapes (x y : Rat) (xs ys : Tape) :
    let l := (ratField x ++ ratField y).length
    let tm := compile (program op).machine
    ∃ n ≤ time op l, ∃ q, tm.Halts n
      (setup ((program op).start, streams (ratField x ++ ratField y ++ xs) ys))
      (setup (q,streams xs (ratField (eval op x y) ++ ys))) :=
  (run op x y xs ys).tapes

/-- A single input tape, three blank tapes at termination and a canonical
rational result. The space bound holds at every prefix of the run. -/
theorem computes (x y : Rat) :
    let l := (ratField x ++ ratField y).length
    let tm := compile (program op).machine
    let input := setup ((program op).start, streams (ratField x ++ ratField y) [])
    ∃ n ≤ time op l, ∃ q, tm.Halts n input (setup (q, streams [] (ratField (eval op x y)))) ∧
      ∀ k ≤ n, ∀ z, tm.run k input = some z → space z.2 ≤ l + 4*time op l + 4 := by
  intro l tm input
  obtain ⟨n,hn,q,h⟩ := tapes op x y [] []
  rw [List.append_nil,List.append_nil] at h
  refine ⟨n,hn,q,h,?_⟩
  intro k hk z hz
  have hs := tm.run_space hz
  simp only [input,streams,setup,space,layout,span_strip,List.length_nil] at hs
  unfold space l
  omega

end IntervalSums.Machine.Canonical
