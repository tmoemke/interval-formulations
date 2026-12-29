/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateRecovery
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of partial objectives

We reserve one extra bit in the size invariant so that two rational
addends cost at most the sum of their budgets. A derivation with t
nodes and b-bit local prices then needs at most b*t bits in either
component. This applies to every partial derivation, whether or not
it can occur below an accepted root.
-/
namespace IntervalSums.Enumerate
open Flow

structure Bits (b : ℕ) (x : ℚ) : Prop where
  num : 2 * x.num.natAbs ≤ 2^b
  den : 2 * x.den ≤ 2^b

namespace Bits

variable {b c : ℕ} {x y : ℚ}

theorem mono (hx : Bits b x) (h : b ≤ c) : Bits c x :=
  let ht := Nat.pow_le_pow_right (by decide : 0 < 2) h
  ⟨hx.num.trans ht,hx.den.trans ht⟩

theorem of_lt (hn : x.num.natAbs < 2^b) (hd : x.den < 2^b) : Bits (b+1) x := by
  constructor <;> rw [pow_succ'] <;> omega

theorem lt (hx : Bits b x) : x.num.natAbs < 2^b ∧ x.den < 2^b := by
  have hn := hx.num
  have hd := hx.den
  have := x.den_pos
  omega

private theorem component {z : ℚ} {u : ℤ}
    (hd : z.den ∣ x.den*y.den)
    (he : z.num * x.den * y.den = u * z.den) :
    z.num.natAbs ≤ u.natAbs := by
  have hp := Nat.mul_pos x.den_pos y.den_pos
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast,mul_assoc] at hn
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [hn]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hp hd)

theorem add (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x+y) := by
  have ha := Nat.mul_le_mul hx.num hy.den
  have hb := Nat.mul_le_mul hy.num hx.den
  have hd := Nat.mul_le_mul hx.den hy.den
  have hu := Rat.add_den_dvd x y
  have hv := (component hu (Rat.add_num_den' x y)).trans (Int.natAbs_add_le _ _)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hv
  have hh := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) hu
  constructor <;> rw [pow_add] <;> nlinarith

theorem mul (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x*y) := by
  have ha := Nat.mul_le_mul hx.num hy.num
  have hd := Nat.mul_le_mul hx.den hy.den
  have hu := Rat.mul_den_dvd x y
  have hv := component hu (Rat.mul_num_den' x y)
  rw [Int.natAbs_mul] at hv
  have hh := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) hu
  constructor <;> rw [pow_add] <;> nlinarith

theorem score {T : Type} (f : T → ℚ) (hf : ∀ t, Bits b (f t)) (x : Flow.Tree T) :
    Bits (b*x.nodes) (x.score f) := by
  induction x with
  | leaf t => simpa [Flow.Tree.nodes,Flow.Tree.score] using hf t
  | unary t x ih =>
    rw [Flow.Tree.nodes,Flow.Tree.score,mul_add,mul_one,add_comm]
    exact (hf t).add ih
  | split t x y hx hy =>
    rw [Flow.Tree.nodes,Flow.Tree.score,mul_add,mul_one,add_comm,mul_add]
    exact (hf t).add (hx.add hy)

variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Protocol.Tag n m)}

theorem valid (f : Decorated.Tuple P X δ H D W → ℚ) (hf : ∀ t, Bits b (f t))
    {s x} (h : (Decorated.grammar P X δ H D W).Valid s x) :
    Bits (b*((n+1)*(H+2))) (x.score f) :=
  (score f hf x).mono (Nat.mul_le_mul_left _ (partial_nodes h))

end Bits
end IntervalSums.Enumerate
