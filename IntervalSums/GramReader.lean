/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An executable indicator for a whole address tag

Block endpoints and recent turns are checked first. All remaining
tests can therefore use the proposed values as constants.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton TurnRead.Physical.Direct

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (u : Bool → Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def pair {J : Type} (f : Bool → Test J) := (f false).both (f true)

def spans : Test Tuple :=
  pair fun b => spanTest (u b) h (τ.2.2.2.2.1 b)

def picks : Test Tuple :=
  pair fun b => choiceTest t h (u b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 τ.2.1 b (τ.1 b)

def counts : Test Tuple :=
  pair fun b => rawTest (u b) h T M (Raw.distance H m h τ.2.1 τ.1 b)
        (τ.2.2.2.2.1 b) τ.2.2.2.2.2 (τ.2.2.2.1 b).val

def reader : Test Tuple :=
  (spanTest t h τ.2.2.2.2.2).both ((spans h u τ).both ((turnTest t h τ.2.1).both
    ((picks t h u T M τ).both ((bucketTest t h (Raw.bands H m h τ.2.1 τ.1) τ.2.2.1.val).both
    (counts h u T M τ)))))

theorem pair_value {J B : Type} [DecidableEq B] (f : Bool → Test J)
    (x : Flow.Tree J) (a b : Bool → B)
    (hf : ∀ i, (f i).eval x = if a i = b i then 1 else 0) :
    (pair f).eval x = if a = b then 1 else 0 := by
  rw [pair,Test.eval_both,hf,hf]
  split_ifs <;> first | norm_num; done | skip
  all_goals
    exfalso
    first | subst b; contradiction | apply ‹a ≠ b›; funext i; cases i <;> assumption

theorem chain {J : Type} {p q : Prop} [Decidable p] [Decidable q]
    (x : Flow.Tree J) {A B : Test J}
    (ha : A.eval x = if p then 1 else 0) (hb : p → B.eval x = if q then 1 else 0) :
    (A.both B).eval x = if p ∧ q then 1 else 0 := by
  rw [Test.eval_both,ha]
  by_cases h : p
  · simp [h,hb h]
  simp [h]

end IntervalSums.Signed.Gram.Literal

