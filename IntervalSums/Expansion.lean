/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpansionGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous expansion and soundness

After fixing the triples, count the right sides with the weight two
per correct prediction. The sum over all right sides factors exactly.
For a suitable right side, the sum of these weights over all assignments
is smaller than the contribution of any one assignment correctly predicting
three quarters of the equations.
-/

namespace IntervalSums.Lower
open Finset

namespace Expansion
variable {n m : ℕ}

def weight (p c : Fin m → Bool) : ℕ :=
  ∏ e, if p e = c e then 2 else 1

theorem weight_eq (p c : Fin m → Bool) :
    weight p c = 2 ^ (univ.filter fun e => p e = c e).card := by
  rw [weight, ← prod_filter, prod_const]

theorem total_weight (p : Fin m → Bool) : ∑ c, weight p c = 3 ^ m := by
  let f := fun (e : Fin m) (b : Bool) => if p e = b then (2 : ℕ) else 1
  have he (e) : ∑ b, f e b = 3 := by
    rw [Fintype.sum_bool]
    unfold f
    cases p e <;> decide
  refine Eq.trans (Fintype.prod_sum (κ := fun _ => Bool) f).symm ?_
  simp only [he, prod_const, card_univ, Fintype.card_fin]

theorem soundness (hn : 0 < n) (p : (Fin n → Bool) → Fin (64 * n) → Bool) :
    ∃ c : Fin (64 * n) → Bool, ∀ z, 64 * n ≤ 4 * (univ.filter fun e => p z e ≠ c e).card := by
  have h : (∑ c, ∑ z, weight (p z) c) < ∑ _ : Fin (64 * n) → Bool, 2 ^ (48 * n) := by
    rw [sum_comm]
    simp only [total_weight, sum_const, smul_eq_mul, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  obtain ⟨c, _, hc⟩ := exists_lt_of_sum_lt h
  refine ⟨c, fun z => ?_⟩
  have hz : weight (p z) c < 2 ^ (48 * n) :=
    (single_le_sum (f := fun z => weight (p z) c) (fun _ _ => Nat.zero_le _) (mem_univ z)).trans_lt hc
  rw [weight_eq, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hz
  have hs := card_filter_add_card_filter_not (s := univ) (fun e => p z e = c e)
  rw [card_univ, Fintype.card_fin] at hs
  change 64 * n ≤ 4 * (univ.filter fun e => ¬ p z e = c e).card
  omega

end Expansion

/-- The two counting arguments give triples and parity bits for every
number of original variables at least six. -/
theorem exists_expanding_system : ExpandingSystemExists := by
  refine ⟨Expansion.D, Expansion.D_pos, fun n hn => ?_⟩
  obtain ⟨I, hI⟩ := Expansion.expanding hn
  obtain ⟨c, hc⟩ := Expansion.soundness (show 0 < n by omega)
    (fun z e => decide (Odd ((I e).val.filter fun i => z i).card))
  exact ⟨fun e => (I e).val, c, fun e => (mem_powersetCard.mp (I e).property).2, hI, hc⟩

end IntervalSums.Lower
