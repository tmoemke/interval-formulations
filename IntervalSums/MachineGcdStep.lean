/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGcdLoop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A Euclidean step from a division subroutine

Save the divisor and divide the two inputs in the opposite order.
Discard the quotient and return the remainder and saved divisor to
the input stream. All rearrangements and the loop test are charged.
-/
namespace IntervalSums.Machine.GcdStep
open Fields SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def discard : Prog := ⟨Fields.Phase, fields Fields.skip, .header false⟩

theorem drop_field (a : Nat) (xs ys : Tape) :
    Runs discard (size a+2) (cons a xs) ys xs ys :=
  ⟨_,Nat.le_refl _,Fields.Phase.done,skip_field a xs ys⟩

variable (divide : Prog)

def Division (l c : Nat) : Prop :=
  ∀ (a b : Nat), 0 < b → size a + size b ≤ l → ∀ xs ys,
    Runs divide c (cons a (cons b xs)) ys xs (cons (a/b) (cons (a%b) ys))

def body : Prog :=
  twice ⋄ swap ⋄ divide ⋄ rev discard ⋄ rev push ⋄ rev push ⋄ swap

def cost (l c : Nat) := c + 11*l + 22

variable {l c : Nat}

theorem body_ok (h : Division divide l c) :
    GcdLoop.Body (body divide) l (cost l c) := by
  intro a b ha hl xs ys
  let r := b%a
  let q := b/a
  have g₁ := duplicate a (cons b xs) ys
  have g₂ := flip a b xs (cons a ys)
  have g₃ := h b a ha (by omega) xs (cons a ys)
  have g₄ := (drop_field q (cons r (cons a ys)) xs).rev
  have g₅ := (move r (cons a ys) xs).rev
  have g₆ := (move a ys (cons r xs)).rev
  have g₇ := flip a r xs ys
  have g := (((((g₁.seq g₂).seq g₃).seq g₄).seq g₅).seq g₆).seq g₇
  have hr : size r ≤ size b := GcdLoop.size_mono (Nat.mod_le b a)
  have hq : size q ≤ size b := GcdLoop.size_mono (Nat.div_le_self b a)
  exact g.mono (by unfold cost; omega)

def time (l c : Nat) := 2 * (l * GcdLoop.budget l (cost l c))

theorem time_mono {l' c' : Nat} (hl : l ≤ l') (hc : c ≤ c') :
    time l c ≤ time l' c' := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul hl
  unfold GcdLoop.budget cost
  omega

theorem run (h : Division divide l c) (a b : Nat) (hl : size a + size b ≤ l) (xs ys : Tape) :
    ∃ n, 2*n ≤ time l c ∧ (GcdLoop.machine (body divide)).Halts n
      (GcdLoop.clean .start (field a ++ field b ++ xs) ys)
      (GcdLoop.clean (.output .done) xs (field (Nat.gcd a b) ++ ys)) := by
  rw [List.append_assoc]
  obtain ⟨n,hn,hs⟩ := GcdLoop.run _ (body_ok divide h) a b hl xs ys
  exact ⟨n,Nat.mul_le_mul_left 2 hn,hs⟩

end IntervalSums.Machine.GcdStep
