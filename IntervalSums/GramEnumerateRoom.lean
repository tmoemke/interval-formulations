/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRawBudget
public import IntervalSums.GramEnumerateSort
public import IntervalSums.UniformOverhead
public import IntervalSums.ExpandedRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common bit budget for candidates before rejection

The two branches use the same source envelope and seed estimate.
Only the direct branch needs enough bits for a full raw number.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

def target (p : Exponent) (n N : ℕ) (Q : ℝ) :=
  Q*rate p n Q + logTwo N

structure Room (n m M N : ℕ) (Q : ℝ) (u : ℕ) (small : Bool) : Prop where
  pos : 1 ≤ u
  grid : 2^m ≤ u
  digits : Packets.digits n ≤ u
  input : enlarged N Q ≤ 2^u
  seed : Nat.card (PhysicalSeeds m M) ≤ 2^u
  envelope : ∑ i : Source m, envelopeAt M i ≤ u
  raw : small = false → ∀ i : Fin (IntervalSums.Full.cap m), Anchor.localBits (D M i.val) ≤ u

variable {n m M N u : ℕ} {p : Exponent} {Q : ℝ} {small : Bool}

theorem target_parts (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) :
    1 ≤ target p n N Q ∧ Q ≤ target p n N Q ∧
    Q*rate p n Q ≤ target p n N Q ∧ logTwo N ≤ target p n N Q := by
  have hp := zero_lt_one.trans_le hQ
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  have hr := le_mul_of_one_le_right hp.le (rate_one p n hp)
  unfold target
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem envelope_limit (p : Exponent) (n m : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ((∑ i : Source m, envelopeAt (moment p n Q) i : ℕ):ℝ) ≤
      572000000 * Allocation.price * 68 * (2^m * rate p n Q) :=
  (LayerPlan.envelope_sum _ _).trans (Tables.total (zero_lt_one.trans_le hQ)
    _ (by unfold Allocation.price; positivity) (by norm_num))

private theorem build (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hu : 8*target p n N Q ≤ u)
    (hg : (2:ℝ)^m ≤ u) (hs : 3584 * seeds M m ≤ u)
    (he : ((∑ i : Source m, envelopeAt M i : ℕ):ℝ) ≤ u)
    (hd : small = false → ∀ i : Fin (IntervalSums.Full.cap m), Anchor.localBits (D M i.val) ≤ u) :
    Room n m M N Q u small := by
  obtain ⟨ht,_,hr,hl⟩ := target_parts p hn hN hQ
  refine ⟨?_,by exact_mod_cast hg,?_,?_,?_,Nat.cast_le.mp he,hd⟩
  · exact_mod_cast (by linarith : (1:ℝ) ≤ u)
  · exact Nat.cast_le.mp ((NamedKey.digits_bound hn hN).trans (by linarith))
  · have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h := enlarged_le p n (hn.trans hN) hQ
    have hh := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 7*(Q*rate p n Q)+logTwo N ≤ u))
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),exp_log hp,Real.rpow_natCast] at hh
    exact_mod_cast h.trans hh
  have hh := (physical_seed_count m M).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs)
  rw [Real.rpow_natCast] at hh
  exact_mod_cast hh

theorem room_of_bounds (p : Exponent) (small : Bool) (a : ℕ) (hn : 2 ≤ n) (hN : n ≤ N)
    (hQ : 1 ≤ Q) {c : ℝ} (hc : 8 ≤ c) (hg : (2:ℝ)^(a+1) ≤ c)
    (hs : 3584 * seeds M (height a Q) ≤ c*target p n N Q)
    (he : ((∑ i : Source (height a Q), envelopeAt M i : ℕ):ℝ) ≤ c*target p n N Q)
    (hd : small = false → ∀ i : Fin (IntervalSums.Full.cap (height a Q)),
      (Anchor.localBits (D M i.val):ℝ) ≤ c*target p n N Q) :
    ∃ u : ℕ, (u:ℝ) ≤ ⌈c+1⌉₊ * target p n N Q ∧ Room n (height a Q) M N Q u small := by
  obtain ⟨ht,hq,_,_⟩ := target_parts p hn hN hQ
  let T := target p n N Q
  let u := ⌈c*T⌉₊
  have hp := zero_le_one.trans ht
  have hu : c*T ≤ u := Nat.le_ceil _
  have hw : (2:ℝ)^(height a Q) ≤ c*T :=
    (height_bounds a hQ).2.1.trans (mul_le_mul hg hq (zero_le_one.trans hQ) (by linarith))
  refine ⟨u,?_,build hn hN hQ ((mul_le_mul_of_nonneg_right hc hp).trans hu)
    (hw.trans hu) (hs.trans hu) (he.trans hu) (fun h i =>
      Nat.cast_le.mp ((hd h i).trans hu))⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hp)
  exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ c) hp)).le.trans (by linarith)

theorem absorb {C x : ℕ} (hN : 2 ≤ N) (d : ℕ) (hu : (u:ℝ) ≤ C*target p n N Q)
    (hx : x ≤ 2^(d*u)) :
    (x:ℝ) ≤ (2:ℝ)^((↑(d*C : ℕ):ℝ)*(Q*rate p n Q)) * (N:ℝ)^(d*C) := by
  apply (Nat.cast_le.mpr hx).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply le_trans _ (le_of_eq (a := (2:ℝ)^((↑(d*C : ℕ):ℝ)*target p n N Q)) ?_)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [target,mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_comm _ (logTwo N),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),exp_log hn]

end
end IntervalSums.Signed.Gram.Candidates
