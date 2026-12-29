/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalWork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The deterministic approximation in the arithmetic model

Preprocessing and local checks are included. Access to the input
tables, evaluation of an input score, natural number arithmetic,
rational arithmetic and ceiling logarithms are primitives.
-/
namespace IntervalSums.Enumerate.Data
open Protocol Optimization Compact

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]


local notation "N₁" => length n s.data.length a.data.length q.data.length (Fintype.card Z)
local notation "result" => d.solve ε q hn he he' s a w c
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

local notation "out" => d.measured ε q hn he he' s a w c

/-- The arithmetic operation allowance and correctness for the
same metered solver. Neither exponent depends on the instance. -/
theorem arithmetic_time :
    ((out).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff cc wc y - ε * mass wc ≤ P.payoff cc wc x)) ∧
    ((out).2 : ℝ) ≤ (2:ℝ)^((165388*2^20*(8250:ℝ))/(ε:ℝ)) * (N₁:ℝ)^8250 := by
  constructor
  · rw [d.measured_eq]
    exact (d.correct ε q hn he he' s a w c).1
  · have hp : 0 < (ε:ℝ) := by exact_mod_cast he
    have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
    simpa only [Nat.cast_ofNat] using Within.real hp hp'
      (d.operations ε q hn he he' s a w c (le_refl _))

end IntervalSums.Enumerate.Data

