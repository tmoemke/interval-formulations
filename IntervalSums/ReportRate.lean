/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRateBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The mixed exponent for the vector and signed constructions -/
namespace IntervalSums.ReportRaw.Raw
open Machine Machine.VectorBudget CutSize Lower Mixed Adaptive.Cap
noncomputable section

variable {V G I : Type} {n L : ℕ} [Fintype I] (p : Raw V G I n)

def Q := 1/(p.ε:ℝ)

theorem one_Q : 1 ≤ p.Q :=
  (one_le_div (by exact_mod_cast p.pos)).mpr (by exact_mod_cast p.one)

theorem source_Q : 1/(p.source.ε:ℝ) = 2*p.Q := by
  rw [p.accuracy,Q]
  ring

theorem rate (r : Exponent) (P : Config n) (hL : 2 ≤ L)
    (hn : n ≤ L) (hm : Fintype.card I ≤ L) (k : ℕ) :
    (((L + 2^p.bits (p.selectedQ r) + 2^Adaptive.Cap.bits P + 2)^k : ℕ) : ℝ) ≤
      ReportRaw.bound L P p.Q (factor L 1 r p.Q) k := by
  have hb := atDigits r hL hn hm (show 1 ≤ 1 by decide) p.source.positive p.source.atMostOne
  rw [p.source_Q] at hb
  have h := p.one_Q
  have h2 : 1 ≤ 2*p.Q := by linarith
  rw [p.selected_bits]
  exact power_bound P hL hn h2 (factor_one hL le_rfl h2 r) hb
    (by nlinarith [mul_le_mul_of_nonneg_left (twice_factor hL r h) (by linarith : 0 ≤ p.Q)]) k

theorem rate_one (P : Config n) (hL : 2 ≤ L)
    (hn : n ≤ L) (hm : Fintype.card I ≤ L) (k : ℕ) :
    (((L + 2^p.bits 1 + 2^Adaptive.Cap.bits P + 2)^k : ℕ) : ℝ) ≤
      ReportRaw.bound L P p.Q (2 * logTwo (2*p.Q)) k := by
  have hb := finite_digits hL hn hm (show 1 ≤ 1 by decide) (show 1 ≤ 1 by decide)
    p.source.positive p.source.atMostOne
  rw [p.source_Q] at hb
  have h := p.one_Q
  have h2 : 1 ≤ 2*p.Q := by linarith
  rw [p.signed_bits]
  apply power_bound P hL hn h2 (term_one le_rfl h2) hb _ k
  have this := log_one (show 2 ≤ 2*p.Q by linarith)
  unfold term
  rw [Upper.log_mul (by norm_num : (0:ℝ) < 2) (by linarith : 0 < 2*p.Q),
    Upper.log_two,Nat.cast_one,mul_one,Upper.log_two]
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ p.Q)]

end
end IntervalSums.ReportRaw.Raw
