/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Running the finite solver with rational tuple prices

The executable input consists of explicit alphabets, decisions for
the local and root tests, and a rational evaluator. The comparison
with the real specification uses monotonicity of the rational cast.
-/
namespace IntervalSums.Enumerate
open Enumeration Protocol Ordinary

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000

variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

local instance stateDecEq [DecidableEq S] : DecidableEq (State n H D S) :=
  fun x y => decidable_of_iff (x.code = y.code) State.code_inj.eq_iff
local instance tagDecEq : DecidableEq (Tag n m) := inferInstance
local instance sourceDecEq [DecidableEq S] : DecidableEq (Decorated.State n H D S (Tag n m)) :=
  inferInstanceAs (DecidableEq (State n H D S × Option (Tag n m)))

abbrev Test (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (W : Decorated.Rules (Tag n m)) :=
  DecidablePred (legal (H:=H) (D:=D) P X δ W)

abbrev Roots (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (W : Decorated.Rules (Tag n m)) :=
  DecidablePred (Decorated.grammar P X δ H D W).root

variable [DecidableEq S] (hD : 0 < D) (s : Input S) (a : Input A)
    (judge : Test P X δ H D W) (roots : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ)

def run :=
  letI : DecidablePred (Decorated.grammar P X δ H D W).root := roots
  (Decorated.grammar P X δ H D W).solve f (tuples judge hD s a).entries

theorem run_visits :
    (run hD s a judge roots f).visits = (tuples judge hD s a).entries.length := by
  unfold run
  exact Flow.System.solve_visits _ _ _

theorem run_none :
    (run hD s a judge roots f).answer = none ↔
      ¬ ∃ t, (Decorated.grammar P X δ H D W).Accepted t := by
  letI : DecidablePred (Decorated.grammar P X δ H D W).root := roots
  exact Flow.System.solve_none_iff _ _ _ (tuples judge hD s a).listed

theorem run_optimal {t q} (h : (run hD s a judge roots f).answer = some (t,q)) :
    (Decorated.grammar P X δ H D W).Accepted t ∧ t.score f = q ∧
    ∀ y, (Decorated.grammar P X δ H D W).Accepted y → y.score f ≤ q := by
  letI : DecidablePred (Decorated.grammar P X δ H D W).root := roots
  exact Flow.System.solve_optimal _ _ _ (tuples judge hD s a).listed h

theorem score_eq {T : Type} (t : Flow.Tree T) {g : T → ℝ} {u : T → ℚ}
    (hu : ∀ i, (u i : ℝ) = g i) : ((t.score u : ℚ) : ℝ) = t.total g := by
  induction t <;> simp only [Flow.Tree.score,Flow.Tree.total,Rat.cast_add, *]

end IntervalSums.Enumerate
