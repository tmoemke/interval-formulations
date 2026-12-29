/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing the coordinate system for the finite-moment construction

The manuscript uses weighted coordinates exactly for exponents
at most log₂(1+n/Q). The remaining branch uses physical positions.
-/
namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

def weightedCase (p : Exponent) (n : ℕ) (Q : ℝ) : Bool :=
  let l := logTwo (1 + n/Q)
  match p with
  | .one => decide (1 ≤ l)
  | .finite u _ => decide (u ≤ l)
  | .infty => false

theorem weightedCase_spec (p : Exponent) (n : ℕ) {Q : ℝ} {m : ℕ}
    (hQ : 0 < Q) (hc : Q ≤ (2:ℝ)^m) :
    (weightedCase p n Q = true ∧ Anchor.AtMost (moment p n Q) p) ∨
    (weightedCase p n Q = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^(moment p n Q)) := by
  obtain ⟨hm,hb,_⟩ := moment_bounds p n hQ
  have phys (h : beta p n Q = logTwo (1 + n / Q)) :
      (n:ℝ)/(2:ℝ)^m ≤ 2^moment p n Q := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hQ hc).trans ?_
    rw [h] at hb
    rw [← Real.rpow_natCast]
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
    rw [exp_log (by positivity)]
    linarith
  cases p with
  | one =>
    by_cases h : 1 ≤ logTwo (1+n/Q)
    · exact .inl ⟨decide_eq_true h,le_trans (by decide : 1 ≤ 2) hm⟩
    exact .inr ⟨decide_eq_false h,phys (min_eq_right (not_le.mp h).le)⟩
  | finite u hu =>
    by_cases h : u ≤ logTwo (1+n/Q)
    · exact .inl ⟨decide_eq_true h,(min_eq_left h).symm.le.trans hb⟩
    exact .inr ⟨decide_eq_false h,phys (min_eq_right (not_le.mp h).le)⟩
  | infty => exact .inr ⟨rfl,phys rfl⟩

end
end IntervalSums.Upper
