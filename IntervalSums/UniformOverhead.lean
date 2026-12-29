/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Overhead at the full physical moment

The comparison seeds use powers of the logarithm of the moment. The
moment itself may grow as the logarithm of the word length. Charging
the higher powers to the larger logarithm avoids a product of the
two leading terms in the bound.
-/
namespace IntervalSums.Upper
open Finset Lower Mixed
noncomputable section

def generalTarget (N : ℕ) (Q : ℝ) := Q * logTwo (2*Q) + logTwo N

variable {n N a b m P : ℕ} {Q : ℝ}

theorem general_parts (hN : 2 ≤ N) (hQ : 1 ≤ Q) :
    1 ≤ generalTarget N Q ∧ Q ≤ generalTarget N Q ∧ logTwo N ≤ generalTarget N Q := by
  have hn := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  have hl : 1 ≤ logTwo (2*Q) := log_two.symm.le.trans (log_mono (by norm_num) (by linarith))
  unfold generalTarget
  constructor
  · linarith [le_mul_of_one_le_right (zero_le_one.trans hQ) hl]
  constructor
  · linarith [le_mul_of_one_le_right (zero_le_one.trans hQ) hl]
  exact le_add_of_nonneg_left (by positivity)

theorem moment_infty_le (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    (moment .infty n Q : ℝ) ≤ 3 + logTwo N := by
  apply (moment_bounds .infty n (zero_lt_one.trans_le hQ)).2.2.trans
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have he : 1 + (n:ℝ)/Q ≤ 2*N := by
    linarith [div_le_self (Nat.cast_nonneg (α := ℝ) n) hQ, (Nat.cast_le (α := ℝ)).mpr hN]
  have hl := log_mono (by positivity) he
  rw [log_mul (by norm_num) (by positivity),log_two] at hl
  change 2 + logTwo _ ≤ _
  linarith


theorem infty_rate (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    Q * rate .infty n Q ≤ 12 * generalTarget N Q := by
  let L := 2 + beta .infty n Q
  have hp := zero_lt_one.trans_le hQ
  have hb := (moment_bounds .infty n hp).2.1.trans (moment_infty_le hn hN hQ)
  have hl : 0 < L := by unfold L; linarith [beta_nonneg .infty n hp]
  have hu : logTwo L ≤ logTwo (2*Q) + 2*(L/Q) := by
    have hh := log_bound (show 0 < L/Q by positivity)
    have h : logTwo L = logTwo (L/Q) + logTwo Q := by
      rw [← log_mul (by positivity) hp,div_mul_cancel₀ _ hp.ne']
    rw [log_mul (by norm_num) hp,log_two]
    linarith
  apply (mul_le_mul_of_nonneg_left hu hp.le).trans
  rw [mul_add,mul_left_comm Q 2,mul_div_cancel₀ _ hp.ne']
  obtain ⟨h₁,_,h₂⟩ := general_parts (hn.trans hN) hQ
  unfold L generalTarget at *
  linarith

theorem general_grid (a : ℕ) (hN : 2 ≤ N) (hQ : 1 ≤ Q) :
    (2:ℝ)^(height a Q) ≤ 2^(a+1)*generalTarget N Q :=
  (height_bounds a hQ).2.1.trans
    (mul_le_mul_of_nonneg_left (general_parts hN hQ).2.1 (by positivity))

theorem general_log_one (P m : ℕ) :
    1 ≤ logTwo (P + Full.cap m + 10 : ℝ) :=
  log_two.symm.le.trans (log_mono (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) (Full.cap m)]))


theorem seed_log_cost (P m : ℕ) :
    seeds P m ≤ 3100 * (((m:ℝ)+1) * (logTwo (P + Full.cap m + 10 : ℝ))^3) := by
  let L := logTwo (P + Full.cap m + 10 : ℝ)
  have hl : 1 ≤ L := general_log_one P m
  have h (k : ℕ) (hk : k ∈ range (Full.cap m)) :
      (Nat.clog 2 (U P k) : ℝ)^2 ≤ (39*L)^2 := by
    have hu := mem_range.mp hk
    have hn : 0 < D P k := by unfold D; omega
    have he : (D P k : ℝ) ≤ P + Full.cap m + 10 := by
      exact_mod_cast (show D P k ≤ P + Full.cap m + 10 by unfold D; omega)
    have hd : logTwo (D P k) ≤ L := log_mono (by positivity) he
    have ht : (Nat.clog 2 (U P k) : ℝ) ≤ 13 * ((width P k : ℝ)+1) := by
      exact_mod_cast width_le P k
    unfold width at ht
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith [clog_le hn]
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  conv_lhs => rw [cap_cast]
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3))
    (by positivity : 0 ≤ (m:ℝ)+1)
  change _ ≤ 3100 * (((m:ℝ)+1)*L^3)
  linarith [show 0 ≤ ((m:ℝ)+1) * L^2 by positivity]

def logFactor (b : ℕ) : ℝ := (1 + 2*((b:ℝ)+3))^(b+3)


theorem poly_log_cost (b m P : ℕ) :
    ((m:ℝ)+1)^b * (logTwo (P + Full.cap m + 10 : ℝ))^3 ≤
      logFactor b * ((2:ℝ)^m + (P + Full.cap m + 10 : ℝ)) := by
  let X := (P + Full.cap m + 10 : ℝ)
  let L := logTwo X
  have hl : 1 ≤ L := general_log_one P m
  have hX : 1 ≤ X := by
    unfold X
    linarith [Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) (Full.cap m)]
  have he : 0 ≤ logFactor b := by unfold logFactor; positivity
  change _ * L^3 ≤ logFactor b * (_ + X)
  rcases le_total L ((m:ℝ)+1) with h|h
  · have hs := polylog (b+3) (one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 2))
    rw [log_dyadic,add_comm 1 (m:ℝ)] at hs
    push_cast at hs
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
      (by positivity : 0 ≤ ((m:ℝ)+1)^b)).trans
    rw [← pow_add]
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) he)
  have hs := polylog (b+3) hX
  push_cast at hs
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h b)
    (by positivity : 0 ≤ L^3)).trans
  rw [← pow_add]
  exact ((pow_le_pow_left₀ (by positivity) (show L ≤ 1 + L by linarith) (b+3)).trans hs).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) he)


theorem general_poly (a b : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    let m := height a Q
    let P := moment .infty n Q
    ((m:ℝ)+1)^b * (logTwo (P + Full.cap m + 10 : ℝ))^3 ≤
      logFactor b * (3 * 2^(a+1) + 14) * generalTarget N Q := by
  intro m P
  apply (poly_log_cost b m P).trans
  rw [mul_assoc (logFactor _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold logFactor; positivity)
  have he : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  have hg : (2:ℝ)^m ≤ 2^(a+1)*generalTarget N Q := general_grid a (hn.trans hN) hQ
  have hp : (P:ℝ) ≤ 3+logTwo N := moment_infty_le hn hN hQ
  obtain ⟨h₁,_,h₂⟩ := general_parts (hn.trans hN) hQ
  rw [cap_cast]
  linarith

theorem general_overhead (a b : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      let m := height a Q
      let P := moment .infty n Q
      seeds P m + extras m b + ((m:ℝ)+1)^b * (logTwo (P + Full.cap m + 10 : ℝ))^3 +
        2^m * rate .infty n Q ≤
        C * (Q * logTwo (2*Q) + logTwo N) := by
  let c := 3100 * (logFactor 1 * (3*2^(a+1)+14)) +
    (1+6*(b:ℝ))^b * 2^(a+1) + logFactor b * (3*2^(a+1)+14) + 2^(a+1)*12
  refine ⟨⌈c⌉₊,?_⟩
  intro n N Q hn hN hQ m P
  have ht := general_parts (hn.trans hN) hQ
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (zero_le_one.trans ht.1))
  have hs := general_poly a 1 hn hN hQ
  simp only [pow_one] at hs
  have h₁ := (seed_log_cost P m).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3100))
  have h₂ := (extras_cost m b).trans
    (mul_le_mul_of_nonneg_left (general_grid a (hn.trans hN) hQ) (by positivity))
  have h₃ := general_poly a b hn hN hQ
  have h₄ := (mul_le_mul_of_nonneg_right (height_bounds a hQ).2.1
    (zero_le_one.trans (rate_one .infty n (zero_lt_one.trans_le hQ)))).trans
    (le_trans (le_of_eq (mul_assoc _ _ _)) (mul_le_mul_of_nonneg_left
      (infty_rate hn hN hQ) (by positivity)))
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by unfold c; ring)

end
end IntervalSums.Upper

