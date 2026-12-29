/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformOverhead
public import IntervalSums.PacketEstimateSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One bit budget for physical rows and seeds at full moment
-/
namespace IntervalSums.Upper
open Finset Lower Mixed
noncomputable section

structure Resources (n m M N : ℕ) (Q : ℝ) (u : ℕ) : Prop where
  pos : 1 ≤ u
  grid : m ≤ u
  digits : Packets.digits n ≤ u
  input : enlarged N Q ≤ 2^u
  seed : Nat.card (PhysicalSeeds m M) ≤ 2^u
  rows : ∀ F : AllocationFamily m, ∀ H : PhysicalHeaders m, Nat.card (F.PhysicalRows M H) ≤ 2^u

variable {N n m M u : ℕ} {Q : ℝ}

private theorem nat_le_dyadic {x : ℕ} (h : (x:ℝ) ≤ (2:ℝ)^(u:ℝ)) : x ≤ 2^u := by
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

theorem enlarged_dyadic (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hu : 6*generalTarget N Q ≤ u) :
    enlarged N Q ≤ 2^u := by
  obtain ⟨h₁,h₂,h₃⟩ := general_parts hN hQ
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply _root_.max_le
  · have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 5 + logTwo N ≤ u)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),exp_log hn] at hh
    norm_num at hh
    rw [← Real.rpow_natCast] at hh
    apply nat_le_dyadic
    push_cast
    linarith [show (2:ℝ) ≤ N by exact_mod_cast hN]

  · apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    have hp := zero_lt_one.trans_le hQ
    exact (exp_log hp).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [log_bound hp]))

theorem general_resources (a : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      ∃ u : ℕ, (u:ℝ) ≤ C * generalTarget N Q ∧
        Resources n (height a Q) (moment .infty n Q) N Q u := by
  obtain ⟨B,hB⟩ := general_overhead a 1
  let c := 6 + (2:ℝ)^(a+1) + 3584 * B + 12 * physicalConstant a
  refine ⟨⌈c+1⌉₊,?_⟩
  intro n N Q hn hN hQ
  let T := generalTarget N Q
  let m := height a Q
  let M := moment .infty n Q
  let u := ⌈c*T⌉₊
  obtain ⟨h₁,h₂,h₃⟩ := general_parts (hn.trans hN) hQ
  have ht : 1 ≤ T := h₁
  have hp : 0 ≤ physicalConstant a := by
    unfold physicalConstant Allocation.price
    positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hu : c*T ≤ u := Nat.le_ceil _
  have fit (k : ℝ) (hk : k ≤ c) := (mul_le_mul_of_nonneg_right hk
    (zero_le_one.trans ht)).trans hu
  have hpow : (0:ℝ) ≤ 2^(a+1) := by positivity
  have hf : 6*T ≤ u := fit 6 (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) B,hpow])
  refine ⟨u,?_,?_,?_,?_,enlarged_dyadic (hn.trans hN) hQ hf,?_,?_⟩

  · apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (c+1)) (zero_le_one.trans ht))
    exact (Nat.ceil_lt_add_one (mul_nonneg hc (zero_le_one.trans ht))).le.trans
      (by linarith)
  · exact_mod_cast (by linarith : (1:ℝ) ≤ u)
  · have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hg : (m:ℝ) ≤ u := hm.trans ((general_grid a (hn.trans hN) hQ).trans
      (fit _ (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) B])))
    exact Nat.cast_le.mp hg
  · have hl : logTwo N ≤ T := h₃
    exact Nat.cast_le.mp ((NamedKey.digits_bound hn hN).trans (by linarith))
  · have hs : seeds M m ≤ B*T := by
      have h := hB n N Q hn hN hQ
      have hx : 0 ≤ extras m 1 := by unfold extras; positivity
      have hy : 0 ≤ ((m:ℝ)+1)^1 * (logTwo (M + Full.cap m + 10 : ℝ))^3 :=
        mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (general_log_one _ _)) _)
      have hz := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^m)
        (zero_le_one.trans (rate_one .infty n (zero_lt_one.trans_le hQ)))
      unfold m M T generalTarget at *
      linarith
    apply nat_le_dyadic
    apply (physical_seed_count m M).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3584)).trans
      ((le_of_eq (mul_assoc _ _ _).symm).trans (fit _ (by unfold c; linarith)))

  · intro F H
    apply nat_le_dyadic
    apply (physical_target a .infty n hQ F H).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (mul_le_mul_of_nonneg_left (infty_rate hn hN hQ) hp).trans
    rw [← mul_assoc,mul_comm (physicalConstant a) 12]
    exact fit _ (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) B,hpow])

theorem general_absorb (hN : 2 ≤ N) {C : ℕ} (e : ℕ)
    (hu : (u:ℝ) ≤ C * generalTarget N Q) :
    (2:ℝ)^(e*u) ≤ (2:ℝ)^((↑(e*C : ℕ):ℝ)*(Q*logTwo (2*Q))) * (N:ℝ)^(e*C) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← Real.rpow_natCast]
  apply le_trans _ (le_of_eq (a := (2:ℝ)^((↑(e*C : ℕ):ℝ)*generalTarget N Q)) ?_)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  rw [generalTarget,mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_comm _ (logTwo N),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),exp_log hn]

end
end IntervalSums.Upper
