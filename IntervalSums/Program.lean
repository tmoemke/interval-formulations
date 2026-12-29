/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Optimization
public import IntervalSums.Bellman

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a finite transition table to the additive guarantee

The solver below accepts a table with arbitrary states and tuple labels.
To use the theorem, prove that the local rules represent the permitted
word and rank pairs and add up to the canonical penalized objective.
All geometric and analytic error estimates are independent of this step.
-/
namespace IntervalSums
open Optimization
noncomputable section

/-- A table and the interpretation of its witnesses. The root may include
one extra unary layer to select the accepting pair of boundary states. -/
structure Program (n H : ℕ) (A B Z : Type) where
  states : List B
  allStates : ∀ b, b ∈ states
  rules : ℕ → B → List (Bellman.Rule B Z ℝ)
  depth : ℕ
  root : B
  word : Bellman.Tree B Z ℝ → Word n A
  ranks : Bellman.Tree B Z ℝ → RankData n H

namespace Program

variable {n H : ℕ} {A S I D B Z : Type} (P : Instance n A S I D)
    [Fintype I] [Fintype D] (w : D → ℝ) (c : Fin n → A → ℝ)
    {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))

def Legal (T : Program n H A B Z) (t : Bellman.Tree B Z ℝ) :=
  Bellman.Valid T.rules T.depth T.root t

/-- The three combinatorial obligations on local tuples. In particular
the score on the right is fixed by the data and the recovered ranks. -/
structure Implements (T : Program n U.H A B Z) : Prop where
  sound : ∀ t, T.Legal t → Feasible P U (T.word t) (T.ranks t)
  complete : ∀ x X, Feasible P U x X → ∃ t, T.Legal t ∧ T.word t = x ∧ T.ranks t = X
  localScore : ∀ t, T.Legal t → t.score =
    penalized P w c (Scale.levels P U) (exponent ε) (T.word t) (T.ranks t)

private theorem realLaws : Bellman.Laws ℝ :=
  ⟨fun _ => le_rfl, fun h h' => h.trans h', le_total, fun h h' => add_le_add h h'⟩

variable {P w c U} {T : Program n U.H A B Z}

/-- The actual return value of the deterministic recursion, compared with
every feasible word. This theorem is conditional on `Implements`. -/
theorem Implements.solve [DecidableEq B] (hT : T.Implements P w c U) (hn : 0 < n)
    (he : 0 < ε) (he' : ε ≤ 1) (feasible : ∃ x, P.Accepted x) :
    ∃ t v, Bellman.solve T.states T.rules T.depth T.root = some (t, v) ∧
      P.Accepted (T.word t) ∧
      ∀ x, P.Accepted x → P.payoff c w x - ε * mass w ≤ P.payoff c w (T.word t) := by
  have hu := Scale.certified P U (by positivity) (by linarith)
  obtain ⟨x₀, hx₀⟩ := feasible
  obtain ⟨X₀, hf₀⟩ := feasible_ranks hu hx₀
  obtain ⟨t₀, ht₀, _⟩ := hT.complete x₀ X₀ hf₀
  obtain ⟨t, v, returned, ht, hv, hbest⟩ := Bellman.solve_exists realLaws
    T.allStates (show ∃ t, Bellman.Valid T.rules T.depth T.root t from ⟨t₀, ht₀⟩)
  have hf := hT.sound t ht
  refine ⟨t, v, returned, hf.1, hf.approximation w c hn he hu (resolution_bound he) ?_⟩
  intro y Y hy
  obtain ⟨u, hleg, hw, hr⟩ := hT.complete y Y hy
  have best : u.score ≤ t.score := (hbest u hleg).trans_eq hv.symm
  rwa [hT.localScore u hleg, hT.localScore t ht, hw, hr] at best

end Program
end
end IntervalSums
