/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Candidate budgets in the two regimes of the rational switch
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

def price := 572000000 * Allocation.price * 68

theorem price_pos : 0 ≤ price := by unfold price Allocation.price; positivity

variable {n m M N : ℕ} {Q : ℝ}

theorem precision (hn : 2 ≤ n) (hN : n ≤ N) (hm : (M:ℝ)^2 ≤ 9 * (2:ℝ)^m)
    (i : Fin (IntervalSums.Full.cap m)) :
    (Anchor.localBits (D M i.val) : ℝ) ≤
      13*(logTwo N + 360000 * 2^m) := by
  have hd : D M i.val ≤ M + IntervalSums.Full.cap m + 10 := by unfold D; omega
  have hl : Anchor.localBits (D M i.val) ≤ Anchor.localBits (M + IntervalSums.Full.cap m + 10) := by
    apply Nat.clog_mono_right
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd 4) _).trans
      (Nat.pow_le_pow_right (by positivity) hd)
  have he : Anchor.localBits (D M i.val) ≤ RawKey.bits n m M 0 := by
    unfold RawKey.bits
    omega
  have h := RawKey.bits_bound hn hN m M 0
  have hr := raw_cost hm
  have ha := header_cost hm
  apply (Nat.cast_le.mpr he).trans
  push_cast at h
  linarith

theorem local_room (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q → ∃ u : ℕ, (u:ℝ) ≤ C*target p n N Q ∧
        Room n (height a Q) (moment p n Q) N Q u false := by
  let c := (300000000008 + price) * (2:ℝ)^(a+1)
  refine ⟨⌈c+1⌉₊,?_⟩
  intro p n N Q hn hN hQ hβ
  let m := height a Q
  let M := moment p n Q
  obtain ⟨ht,hq,hr,hl⟩ := target_parts p hn hN hQ
  have hm : (M:ℝ)^2 ≤ 9 * (2:ℝ)^m :=
    (small_moment hQ hβ).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hg := (height_bounds a hQ).2.1
  have h₀ : (1:ℝ) ≤ 2^(a+1) := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ price*(2:ℝ)^(a+1) := mul_nonneg price_pos (by positivity)
  have hc' : (2:ℝ)^m ≤ 2^(a+1)*target p n N Q :=
    hg.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hd := le_mul_of_one_le_left (zero_le_one.trans ht) h₀
  have hu := mul_nonneg hc (zero_le_one.trans ht)
  apply room_of_bounds p false a hn hN hQ (c := c) (by unfold c; linarith) (by unfold c; linarith)
  · have hs := seed_cost hm
    change 3584 * seeds M m ≤ c * _
    unfold c
    linarith
  · apply (envelope_limit p n m hQ).trans
    have hh := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hg (zero_le_one.trans
        (rate_one p n (zero_lt_one.trans_le hQ)))).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hr (by positivity)))) price_pos
    change price * _ ≤ _
    unfold c
    linarith
  intro _ i
  apply (precision hn hN hm i).trans
  unfold c
  linarith

theorem coded_room (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      logTwo (2*Q) ≤ 3 * rate p n Q → ∃ u : ℕ, (u:ℝ) ≤ C*target p n N Q ∧
        Room n (height a Q) (moment .infty n Q) N Q u true := by
  obtain ⟨B,hB⟩ := general_overhead a 1
  let c := 8 + (2:ℝ)^(a+1) + (3584 + price)*(3*B)
  refine ⟨⌈c+1⌉₊,?_⟩
  intro p n N Q hn hN hQ hβ
  let m := height a Q
  let M := moment .infty n Q
  obtain ⟨ht,hq,hr,hl⟩ := target_parts p hn hN hQ
  have hh : generalTarget N Q ≤ 3 * target p n N Q := by
    unfold generalTarget target
    have := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
    linarith [mul_le_mul_of_nonneg_left hβ (zero_le_one.trans hQ)]
  have he : seeds M m + (2:ℝ)^m * rate .infty n Q ≤
      B * (3 * target p n N Q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    apply le_trans _ (hB n N Q hn hN hQ)
    have hx : 0 ≤ extras m 1 := by unfold extras; positivity
    have hy : 0 ≤ ((m:ℝ)+1)^1 * (logTwo (M + IntervalSums.Full.cap m + 10 : ℝ))^3 :=
      mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (general_log_one _ _)) _)
    unfold M m at *
    linarith only [hx,hy]
  have hc : 0 ≤ (3584 + price)*(3*B) :=
    mul_nonneg (add_nonneg (by norm_num) price_pos) (by positivity)
  have ht' := zero_le_one.trans ht
  have hd : (2:ℝ)^(a+1)*target p n N Q ≥ 0 := by positivity
  have h₀ : (0:ℝ) ≤ 2^(a+1) := by positivity
  have hp := mul_nonneg price_pos
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) ht')
  apply room_of_bounds p true a hn hN hQ (c := c) (by unfold c; linarith) (by unfold c; linarith)
  · have hs : 0 ≤ (2:ℝ)^m * rate .infty n Q :=
      mul_nonneg (by positivity) (zero_le_one.trans (rate_one _ _ (zero_lt_one.trans_le hQ)))
    change 3584 * seeds M m ≤ c * _
    unfold c
    linarith
  · have hs : 0 ≤ seeds M m := sum_nonneg fun _ _ => sq_nonneg _
    apply (envelope_limit .infty n m hQ).trans
    change price * _ ≤ _
    unfold c
    linarith [mul_le_mul_of_nonneg_left he price_pos,mul_nonneg price_pos hs,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B) ht']
  intro h
  contradiction

end
end IntervalSums.Signed.Gram.Candidates
