/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGcdStep
public import IntervalSums.MachineDivApply

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Greatest common divisors on the binary tape machine

The input consists of two consecutive natural fields. The answer is
the canonical field of their greatest common divisor, including the
case of two zero inputs. The bound is cubic in their combined length.
-/
namespace IntervalSums.Machine.Gcd
open Fields Multitape SumProgram

def divide : Prog := ⟨DivisionApply.State,DivisionApply.machine,.header true⟩

theorem division (l : Nat) : GcdStep.Division divide l (DivisionApply.time l) := by
  intro a b _ hl xs ys
  obtain ⟨n,hn,h⟩ := DivisionApply.run a b xs ys
  rw [List.length_append] at hn
  rw [List.append_assoc,List.append_assoc] at h
  have hm := DivisionApply.time_mono hl
  unfold size at hm
  exact ⟨n,by omega,DivisionApply.State.done,h⟩

abbrev State := GcdLoop.State (GcdStep.body divide).State

def machine : Control State := GcdLoop.machine (GcdStep.body divide)
def start : State := .start
def done : State := .output .done
def clean (q : State) (xs ys : Tape) : Config State := GcdLoop.clean q xs ys

def time (l : Nat) := GcdStep.time l (DivisionApply.time l)

theorem time_mono {s t : Nat} (h : s ≤ t) : time s ≤ time t :=
  GcdStep.time_mono h (DivisionApply.time_mono h)

theorem time_eq (l : Nat) : time l = 42*l^3 + 178*l^2 + 316*l := by
  unfold time DivisionApply.time GcdStep.time GcdLoop.budget GcdStep.cost Division.time
  rw [show l * (3*l) = 3*l^2 by rw [Nat.pow_two,Nat.mul_left_comm]]
  rw [show 7*(3*l^2+10*l+16)+6*l+18+11*l+22+2*l+6 = 21*l^2+89*l+158 by omega]
  rw [Nat.mul_add l, Nat.mul_add l, Nat.mul_left_comm l 21, Nat.mul_left_comm l 89,
    Nat.mul_comm l 158, show l*l^2 = l^3 by rw [Nat.pow_succ l 2,Nat.mul_comm],
    ← Nat.pow_two]
  omega

/-- The input and destination suffixes are arbitrary and have no cost. -/
theorem run (a b : Nat) (xs ys : Tape) :
    let l := (field a ++ field b).length
    ∃ n, 2*n ≤ time l ∧ machine.Halts n
      (clean start (field a ++ field b ++ xs) ys)
      (clean done xs (field (Nat.gcd a b) ++ ys)) :=
  GcdStep.run divide (division _) a b (by rw [List.length_append]; exact Nat.le_refl _) xs ys

theorem tapes (a b : Nat) (xs ys : Tape) :
    let l := (field a ++ field b).length
    ∃ n ≤ time l, (compile machine).Halts n
      (setup (clean start (field a ++ field b ++ xs) ys))
      (setup (clean done xs (field (Nat.gcd a b) ++ ys))) := by
  obtain ⟨n,hn,h⟩ := run a b xs ys
  exact ⟨_,hn,simulate _ h⟩

theorem computes (a b : Nat) :
    let l := (field a ++ field b).length
    let tm := compile machine
    let input := setup (clean start (field a ++ field b) [])
    ∃ n ≤ time l, tm.Halts n input (setup (clean done [] (field (Nat.gcd a b)))) ∧
      ∀ k ≤ n, ∀ z, tm.run k input = some z → space z.2 ≤ l + 4*time l + 4 := by
  intro l tm input
  obtain ⟨n,hn,h⟩ := tapes a b [] []
  rw [List.append_nil,List.append_nil] at h
  refine ⟨n,hn,h,?_⟩
  intro k hk z hz
  have hs := tm.run_space hz
  simp only [input,clean,GcdLoop.clean,streams,setup,space,layout,span_strip,List.length_nil] at hs
  unfold space l
  omega

end IntervalSums.Machine.Gcd
