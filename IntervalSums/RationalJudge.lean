/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalChecks
public import IntervalSums.EnumerateExtra
public import IntervalSums.EnumerateRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable decisions for the decorated grammar

The only external decisions are those of the input automaton.
No real comparison or predicate quantifying over unbounded ranks
is required at run time.
-/
namespace IntervalSums.Enumerate
open Protocol

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

abbrev LocalPrice (n m : ℕ) := ℕ → ℕ → ℕ → Tag n m → ℝ

/-- Legality does not inspect the price. It can therefore be compiled
before we substitute the evaluator for the given objective. -/
def localRules (P : Instance n A S I Z) (L : Levels I H) (w : Z → ℝ) (m : ℕ)
    (price : LocalPrice n m) : Decorated.Rules (Tag n m) where
  root := (rules P L w m).root
  leaf := (rules P L w m).leaf
  node := (rules P L w m).node
  price := price

theorem localRules_eq (m : ℕ) (price : LocalPrice n m)
    (h : ∀ e l u b, price e l u b = (rules P L w m).price e l u b) :
    localRules P L w m price = rules P L w m := by
  rw [show price = (rules P L w m).price from funext fun e =>
    funext fun l => funext fun u => funext fun b => h e l u b]
  rfl

namespace Coordinates

def judge [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]
    (C : Coordinates P L w) (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (price : LocalPrice n m) :
    Test P X (d:ℝ) H D (localRules P L w m price) := by
  refine decideLegal P X d _ ?_ ?_
  · intro l u b
    letI := C.checkOpen b 0 l u
    letI := C.checkCorrect b .leaf 0 l u
    exact inferInstanceAs (Decidable (opens P L w b 0 l u ∧ Protocol.correct P L w b .leaf 0 l u))
  · intro e l j u b x y
    exact C.checkStep (e-1) l j u b x y

end Coordinates

def roots [DecidablePred P.initial] [DecidablePred P.final]
    (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (price : LocalPrice n m) :
    Roots P X (d:ℝ) H D (localRules P L w m price) :=
  decideRoot _ P X (d:ℝ) fun b =>
    inferInstanceAs (Decidable (b.2.2 = Turns.memory _ 0))

end IntervalSums.Enumerate

