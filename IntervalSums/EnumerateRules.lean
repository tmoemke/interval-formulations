/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Ordinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing the ordinary transitions with rational arithmetic

All numerical tests are on natural numbers except for the one
rational comparison at a split. The decision procedure uses only
the input transition relation and equality of states.
-/
namespace IntervalSums.Enumerate
open Ordinary Truncation

variable {n H D : ℕ} {S A I Z : Type}
    (P : Instance n A S I Z) (X : Fin n → A → ℕ) (d : ℚ)

def gap (d : ℚ) (b a x : ℕ) : Prop :=
  1 + b + a ≤ x ∧ (x : ℚ) ≤ (1+d) * ((1 : ℚ) + b + a)

theorem gap_iff (b a x : ℕ) : gap d b a x ↔ passes (d:ℝ) b a x := by
  unfold gap passes
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

def allowed (s : State n H D S) : Move n A → Flow.Branch (State n H D S) → Prop
  | .stop, .leaf =>
    s.level.val = 0 ∧ s.lo = s.hi ∧ s.first = s.last ∧
    s.boundary = (0,0)
  | .take i a, .unary v =>
    s.level.val = 0 ∧ s.lo = i.castSucc ∧ i.val < s.hi.val ∧
    s.boundary = (0,0) ∧
    v.level.val = 0 ∧ v.lo = i.succ ∧ v.hi = s.hi ∧ v.last = s.last ∧
    P.transition i s.first a v.first ∧ X i a = 0
  | .left, .unary v =>
    s.level.val = v.level.val + 1 ∧
    v.lo = s.lo ∧ v.hi = s.hi ∧ v.first = s.first ∧ v.last = s.last ∧
    s.boundary = (v.left.val, tau D (2^v.level.val + v.right.val))
  | .right, .unary v =>
    s.level.val = v.level.val + 1 ∧
    v.lo = s.lo ∧ v.hi = s.hi ∧ v.first = s.first ∧ v.last = s.last ∧
    s.boundary = (tau D (2^v.level.val + v.left.val), v.right.val)
  | .take i a, .split v u =>
    s.level.val = v.level.val + 1 ∧ u.level.val = v.level.val ∧
    v.lo = s.lo ∧ u.hi = s.hi ∧ v.hi = i.castSucc ∧ u.lo = i.succ ∧
    v.first = s.first ∧ u.last = s.last ∧
    P.transition i v.last a u.first ∧
    gap d v.right.val u.left.val (X i a) ∧
    s.boundary = (v.left.val,u.right.val)
  | _, _ => False

theorem allowed_iff (s : State n H D S) (m : Move n A) (b : Flow.Branch (State n H D S)) :
    allowed P X d s m b ↔ Rule P X (d:ℝ) s m b := by
  constructor
  · cases m <;> cases b <;> simp only [allowed,gap_iff] <;> intro h <;> try contradiction
    all_goals
      repeat' cases_type And
      constructor <;> assumption
  · intro h
    cases h <;> simp only [allowed,gap_iff] <;> repeat' first | assumption | constructor

def decideRule [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]
    (s : State n H D S) (m : Move n A) (b : Flow.Branch (State n H D S)) :
    Decidable (Rule P X (d:ℝ) s m b) := by
  refine @decidable_of_iff _ _ (allowed_iff P X d s m b) ?_
  cases m <;> cases b <;> simp only [allowed,gap] <;> infer_instance

end IntervalSums.Enumerate

