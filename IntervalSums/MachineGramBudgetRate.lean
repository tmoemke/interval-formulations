/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Comparison of the integer tape resource with the scalar rate -/

namespace IntervalSums.Machine.GramLP
open Lower Upper Signed.Gram Signed.Gram.Parameters

variable (n : ℕ) (p : Power) {ε : ℚ}

theorem order_log (he : 0 < ε) :
    rate p.real n (1/(ε:ℝ)) ≤ logTwo (order p n (1/ε) + 2:ℝ) ∧
    logTwo (order p n (1/ε) + 2:ℝ) ≤ 2 * rate p.real n (1/(ε:ℝ)) := by
  have hp : (0:ℝ) < 1/(ε:ℝ) := by positivity
  rw [order_eq p n (by positivity),Rat.cast_div,Rat.cast_one]
  obtain ⟨_,hl,hu⟩ := moment_bounds p.real n hp
  have hb := beta_nonneg p.real n hp
  refine ⟨log_mono (by positivity) (by linarith),?_⟩
  have h := log_mono (by positivity : 0 < (moment p.real n (1/(ε:ℝ)):ℝ) + 2)
    (show (moment p.real n (1/(ε:ℝ)):ℝ) + 2 ≤ (2+beta p.real n (1/(ε:ℝ)))^2 by
      nlinarith only [hu,hb,sq_nonneg (beta p.real n (1/(ε:ℝ)))])
  rw [log_pow,Nat.cast_ofNat] at h
  exact h

theorem expansion_bounds (he : 0 < ε) (h1 : ε ≤ 1) :
    let a := 1/(ε:ℝ) * rate p.real n (1/(ε:ℝ))
    (2:ℝ)^a ≤ expansion n p ε ∧ (expansion n p ε:ℝ) ≤ (2:ℝ)^((2:ℝ)^19 * a) := by
  intro a
  have hQ : 1 ≤ 1/(ε:ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast h1)
  have hl := order_log n p he
  have hn := zero_le_one.trans (rate_one p.real n (zero_lt_one.trans_le hQ))
  let M := (order p n (1/ε):ℝ) + 2
  have hm : 0 < M := by unfold M; positivity
  have h :
      (expansion n p ε:ℝ) = (2:ℝ)^(logTwo M * 2^height 17 (1/(ε:ℝ))) := by
    rw [expansion,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    show M ^ (2^depth 17 (1/ε)) = _
    rw [depth_eq 17 (by positivity),Rat.cast_div,Rat.cast_one,
      ← exp_log hm,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Nat.cast_pow,Nat.cast_ofNat]
    rw [exp_log hm]
  rw [h]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold a
    rw [mul_comm]
    exact mul_le_mul hl.1 (cover 17 hQ) (by positivity) (hn.trans hl.1)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (mul_le_mul hl.2 (height_bounds 17 hQ).2.1 (by positivity) (by positivity)).trans_eq ?_
  unfold a
  ring

end IntervalSums.Machine.GramLP
