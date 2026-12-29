/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedTheorem
public import IntervalSums.ReportRateBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Choosing the count graph for real data
The existential LP permits arbitrary positive real scales, real
Lipschitz rewards, real request weights and an arbitrary real exponent.
Only the construction-time theorem requires a rational representation.
-/
namespace IntervalSums.MixedService
open CutParameters CutSize Mixed MixedTransfer Lower
noncomputable section

def compare (m n k : ℕ) (ε : ℝ) :=
  if width m n k ε ≤ width m n 0 ε then k else 0

def bestQ (m n : ℕ) (ε : ℝ) : Exponent → ℕ
  | .one => compare m n 1 ε
  | .finite x _ => compare m n ⌈x⌉₊ ε
  | .infty => 0

theorem bestQ_allowed (m n : ℕ) (ε : ℝ) (r : Exponent) :
    admissible r (bestQ m n ε r) := by
  intro hn
  cases r with
  | one =>
    simp only [bestQ,compare] at hn ⊢
    split <;> simp_all [Anchor.AtMost]
  | finite x _ =>
    simp only [bestQ,compare] at hn ⊢
    split
    · exact Nat.le_ceil x
    next h => exact (hn (if_neg h)).elim
  | infty => exact (hn rfl).elim

variable {m n k N : ℕ} {ε : ℝ}

theorem finite_width (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hk : 0 < k) :
    Digits N (width m n (compare m n k ε) ε) (1/(ε/2))
      (min (term 1 k (1/(ε/2))) (logTwo N)) := by
  have ha := width_bound hε h1 m n k
  rw [if_neg hk.ne'] at ha
  have hb := width_bound hε h1 m n 0
  rw [if_pos rfl] at hb
  apply digits_best hN hn hm (show 1 ≤ 1 by decide) hk (by positivity) (by linarith)
  have he : width m n (compare m n k ε) ε = min (width m n k ε) (width m n 0 ε) := by
    unfold compare
    split
    · exact (min_eq_left ‹_›).symm
    next h => exact (min_eq_right (not_le.mp h).le).symm
  rw [he,Nat.cast_min,Nat.cast_min,mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min ha (by push_cast; rwa [← mul_assoc])

theorem best_width (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (hε : 0 < ε) (h1 : ε ≤ 1) (r : Exponent) :
    Digits N (width m n (bestQ m n ε r) ε) (1/(ε/2))
      (factor N 1 r (1/(ε/2))) := by
  cases r with
  | one => exact finite_width hN hn hm hε h1 (by decide)
  | finite x hx => exact finite_width hN hn hm hε h1 (Nat.ceil_pos.mpr (by linarith))
  | infty =>
    have hb := width_bound hε h1 m n 0
    rw [if_pos rfl] at hb
    exact digits_uniform hN hn (by positivity : 0 < ε/2) hb

theorem best_rate (P : Adaptive.Cap.Config n) (hN : 2 ≤ N)
    (hn : n ≤ N) (hm : m ≤ N) (hε : 0 < ε) (h1 : ε ≤ 1) (r : Exponent) (l : ℕ) :
    (((N + 2^width m n (bestQ m n ε r) ε + 2^Adaptive.Cap.bits P + 2)^l : ℕ) : ℝ) ≤
      ReportRaw.bound N P (1/ε) (factor N 1 r (1/ε)) l := by
  have hb := best_width hN hn hm hε h1 r
  have hQ : 1 ≤ 1/ε := (one_le_div hε).mpr h1
  have hq : 1 ≤ 2*(1/ε) := by linarith
  rw [show 1/(ε/2) = 2*(1/ε) by ring] at hb
  apply ReportRaw.power_bound P hN hn hq (factor_one hN le_rfl hq r) hb _ l
  nlinarith [mul_le_mul_of_nonneg_left (ReportRaw.twice_factor hN r hQ) (by linarith : 0 ≤ 1/ε)]

end
end IntervalSums.MixedService
