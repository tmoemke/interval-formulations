/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common interface for arithmetic followed by fraction reduction

Addition and multiplication first write a signed numerator over the product
of the two denominators. The unreduced field is at most twice as long as
the operands together. A single wrapper can therefore bound reduction for
both operations in terms of the original request length.
-/
namespace IntervalSums.Machine.Canonical
open Fields Multitape SumProgram
open RationalSum (operand fraction signed)
local infixl:60 " ⋄ " => SumProgram.seq

inductive Kind where
  | add | mul
  deriving DecidableEq, Repr

def eval : Kind → Rat → Rat → Rat
  | .add, x, y => x+y
  | .mul, x, y => x*y

def raw : Kind → Prog
  | .add => RationalSum.program
  | .mul => ⟨Product.State,Product.machine,.start⟩

def rawTime : Kind → Nat → Nat
  | .add => RationalSum.stackTime
  | .mul => Product.time

def negative : Kind → Bool → Bool → Nat → Nat → Nat → Nat → Bool
  | .add, s, t, a, b, c, d => sign s t (a*d) (b*c)
  | .mul, s, t, _, _, _, _ => s ^^ t

def magnitude : Kind → Bool → Bool → Nat → Nat → Nat → Nat → Nat
  | .add, s, t, a, b, c, d => mag s t (a*d) (b*c)
  | .mul, _, _, a, _, c, _ => a*c

variable (op : Kind)

def result (s t : Bool) (a b c d : Nat) :=
  operand (negative op s t a b c d) (magnitude op s t a b c d) (b*d)

theorem raw_run (s t : Bool) (a b c d : Nat) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    Runs (raw op) (rawTime op l)
      (operand s a b ++ operand t c d ++ xs) ys xs (result op s t a b c d ++ ys) := by
  cases op with
  | add => exact RationalSum.run s t a b c d xs ys
  | mul =>
    obtain ⟨n,hn,h⟩ := Product.run s t a b c d xs ys
    exact ⟨n, Nat.le_trans (by omega : n ≤ 2*n) hn, Product.State.done, h⟩

theorem length_result (s t : Bool) (a b c d : Nat) :
    (result op s t a b c d).length ≤ 2*(operand s a b ++ operand t c d).length := by
  cases op with
  | add => exact RationalSum.length_result s t a b c d
  | mul =>
    have hn := Product.field_mul a c
    have hd := Product.field_mul b d
    simp only [result,magnitude,operand,Product.operand,List.length_cons,List.length_append]
    omega

theorem signed_product (s t : Bool) (a c : Nat) :
    signed (s ^^ t) (a*c) = signed s a * signed t c := by
  cases s <;> cases t <;> simp [signed, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

theorem value_result (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    fraction (negative op s t a b c d) (magnitude op s t a b c d) (b*d) =
      eval op (fraction s a b) (fraction t c d) := by
  cases op with
  | add =>
    have he := RationalSum.read_result s t a b c d hb hd []
    rw [RationalSum.result,RationalSum.read_operand] at he
    exact (Prod.mk.inj he).1
  | mul =>
    rw [negative,magnitude,eval,fraction,fraction,fraction,signed_product,
      Int.natCast_mul,Rat.divInt_mul_divInt]

def copy : Prog := ⟨Fields.Phase, fields Fields.copy, .sign⟩

theorem copy_run (x : Rat) (xs ys : Tape) :
    Runs copy (2*(ratField x).length+3) (ratField x ++ xs) ys xs (ratField x ++ ys) :=
  ⟨_,Nat.le_refl _,Fields.Phase.done,copy_rat x xs ys⟩

variable (reduce : Prog) (cost : Nat → Nat)

/-- The reducer consumes one signed fraction and emits its canonical field. -/
def Reduces : Prop :=
  ∀ (s : Bool) (a b : Nat) (xs ys : Tape),
    Runs reduce (cost (operand s a b).length) (operand s a b ++ xs) ys xs
      (ratField (fraction s a b) ++ ys)

def compose := raw op ⋄ rev reduce ⋄ copy

def allowance (l : Nat) := rawTime op l + 3*cost (2*l) + 5

theorem compose_run (h : Reduces reduce cost) (hm : ∀ {i j}, i ≤ j → cost i ≤ cost j)
    (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    Runs (compose op reduce) (allowance op cost l)
      (operand s a b ++ operand t c d ++ xs) ys xs
      (ratField (eval op (fraction s a b) (fraction t c d)) ++ ys) := by
  intro l
  let z := eval op (fraction s a b) (fraction t c d)
  have hc : Runs reduce (cost (2*l)) (result op s t a b c d ++ ys) xs ys (ratField z ++ xs) := by
    have he := h (negative op s t a b c d) (magnitude op s t a b c d) (b*d) ys xs
    rw [value_result op s t a b c d hb hd] at he
    exact he.mono (hm (length_result op s t a b c d))
  have hl : (ratField z).length ≤ cost (2*l) := by
    obtain ⟨n,hn,q,hq⟩ := hc
    have he := Apply.dst_length _ hq.1
    change (ratField z ++ xs).length ≤ xs.length + n at he
    rw [List.length_append] at he
    omega
  have he := ((raw_run op s t a b c d xs ys).seq hc.rev).seq (copy_run z xs ys)
  exact he.mono (by unfold allowance; unfold l at *; omega)

end IntervalSums.Machine.Canonical
