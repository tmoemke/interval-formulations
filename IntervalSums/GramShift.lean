/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTurns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift slacks before averaging

At one derivation these coordinates may be negative. The averages
over the exact shifts give the usual nonnegative slack coordinates.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated

variable {n H D k K : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

def cost (H h K r : ℕ) (b : Bool) (q : ℚ) : ℚ :=
  ∑ i ∈ range K, if Shift.Records H h K r b (i+1) then 2^((i+1)/2) / q else 0

def penalty (H h K r : ℕ) (q : ℚ) : ℚ :=
  36 * (1/q + cost H h K r false q + cost H h K r true q)

theorem cost_cast (H h K r : ℕ) (b : Bool) (q : ℚ) :
    (cost H h K r b q : ℝ) = Shift.charge H h K r b q := by
  rw [cost,Rat.cast_sum,Shift.charge]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [Shift.invRes]

theorem penalty_cast (H h K r : ℕ) (q : ℚ) :
    (penalty H h K r q : ℝ) = Shift.penalty H h K r q := by
  simp [penalty,Shift.penalty,cost_cast]

variable (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ)

def shiftSlack (j : Bool × Fin K) : Automaton (Decor P X δ H D W) Bool :=
  readAt turn t h (fun u : Fin (2^K) => 1 / 2^j.2.val -
    if Shift.Records H h K (u.val * 2^h) j.1 (j.2.val+1) then 1 else 0)


def penaltySlack (K : ℕ) (q : ℚ) : Automaton (Decor P X δ H D W) Bool :=
  readAt turn t h (fun u : Fin (2^K) => 18 / q - penalty H h K (u.val * 2^h) q / 18)

variable (hw : TurnRead.Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x)
include hw hk hh hx

theorem shiftSlack_value (j : Bool × Fin K) :
    ((shiftSlack turn t h j).value x : ℝ) = 1 / 2^j.2.val -
      if Shift.Records H h K (TurnRead.rank x t) j.1 (j.2.val+1) then 1 else 0 := by
  rw [shiftSlack,readAt_value turn t h _ hw hk hh hx]
  simp only [Turns.records (Nat.succ_le_of_lt j.2.isLt) H h (TurnRead.rank x t) j.1]
  split <;> simp

theorem penaltySlack_value (q : ℚ) :
    ((penaltySlack turn t h K q).value x : ℝ) =
      18 / (q:ℝ) - Shift.penalty H h K (TurnRead.rank x t) q / 18 := by
  rw [penaltySlack,readAt_value turn t h _ hw hk hh hx,
    ← Turns.fee_eq H h K (TurnRead.rank x t)]
  simp [penalty_cast,Turns.fee]

end IntervalSums.Flow.TreeGram.Automaton
