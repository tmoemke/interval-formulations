/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramShift
public import IntervalSums.GramRanks
public import IntervalSums.TurnReadLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift inequalities for signed combinations of legal trees

The record for a direction and distance is a two-state automaton.
Normalizing and imposing nonnegativity on its signed mean recovers
the shift inequality. A truthful mixture of exact shifted trees
has the required nonnegativity.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Signed

variable {n H D k K : ℕ} {S A I Z B Ω : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

section Signed

variable [Fintype Ω] (x : Ω → Tree (Decor P X δ H D W))
    (p : Ω → ℝ) (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ)

def shiftEntry (ω : Ω) (j : Bool × Fin K) : ℝ :=
  (shiftSlack turn t h j).value (x ω)

theorem shift_positive (hw : TurnRead.Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    (hx : ∀ ω, (grammar P X δ H D W).Accepted (x ω)) (ht : ∑ ω, p ω = 1) :
    Positive p (shiftEntry (K := K) x turn t h) ↔
      ShiftInequalities p (fun ω => TurnRead.rank (x ω) t) H h K := by
  have he (j : Bool × Fin K) :
      table p (shiftEntry x turn t h) j =
        1 / 2^j.2.val - ∑ ω, if Shift.Records H h K (TurnRead.rank (x ω) t) j.1 (j.2.val+1)
          then p ω else 0 := by
    simp only [table,eval,shiftEntry,fun ω => shiftSlack_value turn t h hw hk hh (hx ω) j,
      mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,← sum_mul,ht,one_mul]

  constructor
  · intro hp b i hi
    have hu := hp (b,⟨i,hi⟩)
    rw [he,sub_nonneg] at hu
    exact hu
  intro hi j
  rw [he,sub_nonneg]
  exact hi _ _ j.2.isLt

end Signed

section Exact

variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) (k : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (t : Fin (n+1)) (h : ℕ) (hk : K ≤ k) (hh : h ≤ V.H+1)

local notation "samples" => TurnRead.pick P V k hε hε'
local notation "W₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H

include hk hh

theorem shift_average (ω : AcceptedWord P) (j : Bool × Fin K) :
    averaged W₀ (shiftEntry samples id t h) ω j =
      ShiftRows.slack (fun x : AcceptedWord P => (Scale.ranks P V x.val).r t)
        V.H h K ω j := by
  let r := (Scale.ranks P V ω.val).r t
  have he (i : Fin (2^V.H)) :
      shiftEntry samples id t h (ω,i) j = 1 / 2^j.2.val -
        if Shift.Records V.H h K (r + i.val) j.1 (j.2.val+1) then 1 else 0 := by
    have hx := (TurnRead.exact P V k hε hε' ω.property i).choose_spec
    unfold shiftEntry TurnRead.pick
    rw [shiftSlack_value id t h (TurnRead.carries k) hk hh hx.1,hx.2.2]
  simp only [averaged,average,he,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    ← sum_mul,ShiftRows.normal,one_mul,ShiftRows.slack,r]


theorem shift_nonneg (ω : AcceptedWord P) (j : Bool × Fin K) :
    0 ≤ averaged W₀ (shiftEntry samples id t h) ω j := by
  rw [shift_average P V k hε hε' t h hk hh]
  exact ShiftRows.slack_nonneg _ _ _ _

end Exact
end IntervalSums.Flow.TreeGram.Automaton
