/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size in the uniform error regime

The unbounded physical word length appears only through the logarithm
of the input size. A logarithm of a quotient controls the mixed term
even when the physical word is extremely long.
-/

namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

def U₀ (n : ℕ) := Nat.clog 2 (n+2) + 10

def T (n m : ℕ) := Nat.clog 2 (2^m * U₀ n)

def uniformBits (n m : ℕ) : ℝ :=
  2^m * (T n m : ℝ) + ((m:ℝ)+1)^2 * (T n m : ℝ)^2

variable {N n m a : ℕ} {Q : ℝ} {p : Exponent}

theorem input_log (hn : 2 ≤ n) (hN : n ≤ N) : 1 ≤ logTwo N := by
  exact log_two.symm.le.trans (log_mono (by norm_num) (by exact_mod_cast hn.trans hN))

theorem input_bound (hn : 2 ≤ n) (hN : n ≤ N) : (U₀ n : ℝ) ≤ 13 * logTwo N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : (n:ℝ)+2 ≤ 2*N := by exact_mod_cast (show n+2 ≤ 2*N by omega)
  have he := log_mono (by positivity) hu
  rw [log_mul (by norm_num) hp,log_two] at he
  have hl := clog_le (n := n+2) (by omega)
  rw [U₀]
  push_cast at *
  linarith [input_log hn hN]

theorem fourth (m : ℕ) : ((m:ℝ)+1)^4 ≤ 6561 * 2^m := by
  have he := polylog 4 (show (1:ℝ) ≤ 2^m from one_le_pow₀ (by norm_num))
  rw [log_dyadic,add_comm 1 (m:ℝ)] at he
  norm_num at he
  exact he

theorem uniform_terms (n m : ℕ) :
    uniformBits n m ≤ (2:ℝ)^m * (2*m+1) + 200000 * (2^m + U₀ n) := by
  have hu : (1:ℝ) ≤ U₀ n := by exact_mod_cast (show 1 ≤ U₀ n by unfold U₀; omega)
  have hp : (0:ℝ) < U₀ n := by linarith
  have hl := log_nonneg hu
  have ht : (T n m : ℝ) ≤ m + logTwo (U₀ n) + 1 := by
    have := clog_le (n := 2^m * U₀ n) (by unfold U₀; positivity)
    push_cast at this
    rwa [log_mul (by positivity) hp,log_dyadic] at this
  have hq : (0:ℝ) < 2^m := by positivity
  have hs : (2:ℝ)^m * (T n m : ℝ) ≤ 2^m * (2*m+1) + 2 * U₀ n := by
    have he := log_bound (show (0:ℝ) < U₀ n / 2^m by positivity)
    have hlog : logTwo ((U₀ n:ℝ)/2^m) = logTwo (U₀ n) - m := by
      rw [← log_dyadic m,logTwo,Real.log_div hp.ne' hq.ne',sub_div]; rfl
    rw [hlog] at he
    have hm := mul_le_mul_of_nonneg_left he hq.le
    rw [mul_left_comm,mul_div_cancel₀ _ hq.ne'] at hm
    linarith [mul_le_mul_of_nonneg_left ht hq.le]
  have hw : (1 + logTwo (U₀ n))^4 ≤ 6561 * U₀ n := by
    have := polylog 4 hu
    norm_num at this
    exact this
  have ht₄ : (T n m : ℝ)^4 ≤ 16 * (((m:ℝ)+1)^4 + (1 + logTwo (U₀ n))^4) := by
    rcases le_total ((m:ℝ)+1) (1 + logTwo (U₀ n)) with h|h
    · have h' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (T n m))
        (show (T n m : ℝ) ≤ 2 * (1 + logTwo (U₀ n)) by linarith) 4
      rw [mul_pow] at h'
      linarith [show (0:ℝ) ≤ ((m:ℝ)+1)^4 by positivity]
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (T n m))
      (show (T n m : ℝ) ≤ 2 * (m+1:ℝ) by linarith) 4
    rw [mul_pow] at h'
    linarith [show (0:ℝ) ≤ (1 + logTwo (U₀ n))^4 by positivity]
  unfold uniformBits
  linarith [fourth m,sq_nonneg (((m:ℝ)+1)^2 - (T n m : ℝ)^2)]

def target (p : Exponent) (n N : ℕ) (Q : ℝ) := Q * rate p n Q + logTwo N

theorem target_pos (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    0 < target p n N Q := by
  have h := rate_one p n (zero_lt_one.trans_le hQ)
  have := input_log hn hN
  unfold target
  positivity

theorem main_le (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N) (Q : ℝ) :
    Q * rate p n Q ≤ target p n N Q :=
  le_add_of_nonneg_right (zero_le_one.trans (input_log hn hN))

theorem resolution_rate (a : ℕ) (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    (2:ℝ)^(height a Q) * rate p n Q ≤ 2^(a+1) * target p n N Q := by
  have h := rate_one p n (zero_lt_one.trans_le hQ)
  apply (mul_le_mul_of_nonneg_right (height_bounds a hQ).2.1 (zero_le_one.trans h)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (main_le p hn hN Q) (by positivity)

def uniformConstant (a : ℕ) : ℝ := ((2*a+3+200000 : ℝ) + 4) * 2^(a+1) + 2600000

theorem uniform_bound (a : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (h : Real.sqrt Q ≤ beta p n Q) :
    uniformBits n (height a Q) ≤ uniformConstant a * target p n N Q := by
  let m := height a Q
  have hq : (0:ℝ) < 2^m := by positivity
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have he : (m:ℝ) ≤ a + 2 * rate p n Q + 1 :=
    (height_bounds a hQ).2.2.trans (by linarith [large_rate hQ h])
  have h₂ : (2:ℝ)^m ≤ 2^m * rate p n Q := le_mul_of_one_le_right hq.le hr
  have h₃ : (2:ℝ)^m * rate p n Q ≤ 2^(a+1) * target p n N Q := resolution_rate a p hn hN hQ
  have h₄ : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  apply (uniform_terms n m).trans
  unfold uniformConstant
  linarith [mul_le_mul_of_nonneg_left he hq.le,input_bound hn hN,
    mul_le_mul_of_nonneg_left (h₂.trans h₃) (Nat.cast_nonneg (α := ℝ) a)]

end
end IntervalSums.Upper
