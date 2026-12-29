/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBatch
public import IntervalSums.GramWork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The cost of the full family of frames

A comparison script and its seed can be charged once per frame even
if the enumerator repeats the entire computation for each script.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform Mixed Lower
noncomputable section

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {p : Exponent} {n N e : ℕ} {Q ε : ℝ}

def bound (p : Exponent) (n N : ℕ) (Q : ℝ) (i : ℕ) :=
  (2:ℝ)^((i:ℝ)*(Q*rate p n Q)) * (N:ℝ)^i

theorem unfold_bound (hN : 2 ≤ N) (p : Exponent) (n : ℕ) (Q : ℝ) (i : ℕ) :
    bound p n N Q i = (2:ℝ)^((i:ℝ)*target p n N Q) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [bound,target,mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_comm _ (logTwo N),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),exp_log hn]

theorem bound_mono (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) {i j : ℕ} (h : i ≤ j) :
    bound p n N Q i ≤ bound p n N Q j := by
  rw [unfold_bound (hn.trans hN),unfold_bound (hn.trans hN)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (zero_le_one.trans (target_parts p hn hN hQ).1))

private theorem extra_unit {t x c : ℝ} (ht : 1 ≤ t) (hx : x ≤ (2:ℝ)^(c*t)) :
    x + 1 ≤ (2:ℝ)^((⌈c⌉₊+1:ℝ)*t) := by
  have h : x ≤ (2:ℝ)^((⌈c⌉₊:ℝ)*t) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans ht)))
  have ht' := zero_le_one.trans ht
  have h₀ : 1 ≤ (2:ℝ)^((⌈c⌉₊:ℝ)*t) := Real.one_le_rpow (by norm_num) (by positivity)
  rw [add_mul,one_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact (by linarith : x+1 ≤ (2:ℝ)^((⌈c⌉₊:ℝ)*t)*2).trans
    (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) ht) (by positivity))

theorem batch_bound {j w b : ℕ} {c : ℝ} (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hj : (j:ℝ) ≤ (2:ℝ)^(c * target p n N Q)) (hw : (charge w:ℝ) ≤ bound p n N Q b) :
    (batch j w : ℝ) ≤ bound p n N Q (⌈c⌉₊+1+(⌈(b:ℝ)⌉₊+1)) := by
  have ht := (target_parts p hn hN hQ).1
  rw [unfold_bound (hn.trans hN)] at hw ⊢
  simp only [batch,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact dyadic_product (by positivity) (extra_unit ht hj) (extra_unit ht hw)

variable {S A I Z : Type} [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
    {P : Instance n A S I Z} (V : Scale.Reduction n (Scale.scales P) ε)

abbrev Labels := TurnRead.Choice P V (Grammar.memoryAt ε)

theorem labels_bound (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (he : 0 < ε) (he' : ε ≤ 1) :
    (Nat.card (Labels V):ℝ) ≤ (2:ℝ)^((Time.D' 0 104:ℝ)*target p n N (1/ε)) := by
  classical
  have a := Grammar.resources_sq V he he' (by omega) (by omega) (by omega) (by omega)
    (Time.enumeration n N ε p 0)
  rw [← unfold_bound (hn.trans hN),Nat.card_eq_fintype_card]
  exact Time.cost_le p 0 104 hn hN he he' le_rfl
    (le_trans a.choice (Nat.pow_le_pow_left (Nat.le_add_right _ _) 104))

private theorem general_le (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hc : logTwo (2*Q) ≤ 3 * rate p n Q) :
    generalTarget N Q ≤ 3 * target p n N Q := by
  unfold generalTarget target
  have hh := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  linarith [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hQ)]

private theorem coded_jobs (a e : ℕ) :
    ∃ c : ℝ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ) (Y : Type),
      2 ≤ n → n ≤ N → 1 ≤ Q → logTwo (2*Q) ≤ 3 * rate p n Q →
      (Nat.card Y:ℝ) ≤ (2:ℝ)^((Time.D' 0 104:ℝ) * target p n N Q) →
      (Nat.card (Scripts n (height a Q) e × Y × Skeleton n (height a Q) e):ℝ) ≤
        (2:ℝ)^(c * target p n N Q) := by
  obtain ⟨d,hd⟩ := skeleton_size a e
  refine ⟨factor (16*e) a * 13 * 3 + ((Time.D' 0 104:ℝ) + d*3),?_⟩
  intro p n N Q Y hn hN hQ h hy
  classical
  have hg := general_le hn hN hQ h
  have hx := scripts_real a e (B := Unit) (J := Location (height a Q) e × Bool)
    hn hN hQ ((Nat.card_eq_fintype_card.symm).trans_le (location_bound _ _))
  rw [Nat.card_eq_fintype_card (α := Unit),Fintype.card_unit,Nat.cast_one,mul_one] at hx
  rw [Nat.card_prod,Nat.card_prod (α := Y),Nat.cast_mul,Nat.cast_mul]
  refine dyadic_product (by positivity) (hx.trans ?_)
    (dyadic_product (by positivity) hy ((hd n N Q hn hN hQ).trans ?_))
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc _ 3]
    exact mul_le_mul_of_nonneg_left hg (by unfold factor Uniform.cost; positivity)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem local_batch_bound (e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 0 < ε → ε ≤ 1 →
      beta p n (1/ε) ≤ Real.sqrt (1/ε) →
      (localBatch P V μ hμ weighted (Labels V) (height 17 (1/ε)) (moment p n (1/ε)) e:ℝ) ≤
        bound p n N (1/ε) C := by
  obtain ⟨b,hb⟩ := direct_bound 17 e
  refine ⟨⌈(Time.D' 0 104:ℝ) + localHeaderCost 17 e⌉₊+1+(⌈(b:ℝ)⌉₊+1),?_⟩
  intro p n N ε S A I Z _ _ _ _ P V μ hμ w hn hN hi hs ha hz he he' h
  have hQ := (one_le_div he).mpr he'
  have hy := labels_bound V p hn hN hi hs ha hz he he'
  have hw := hb p n N (1/ε) ε S A I Z P V μ hμ w hn hN hi hz he le_rfl hQ h
  unfold localBatch
  refine batch_bound (b := b) (c := (Time.D' 0 104:ℝ) + localHeaderCost 17 e) hn hN hQ ?_ hw
  rw [Nat.card_prod,Nat.cast_mul]
  exact dyadic_product (Nat.cast_nonneg _) hy (small_header 17 p e hn hN hQ h)

theorem coded_batch_bound (e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 0 < ε → ε ≤ 1 →
      logTwo (2*(1/ε)) ≤ 3 * rate p n (1/ε) →
      (codedBatch P V μ hμ (Labels V) (height 17 (1/ε)) (moment .infty n (1/ε)) e:ℝ) ≤
        bound p n N (1/ε) C := by
  obtain ⟨b,hb⟩ := compressed_bound 17 e
  obtain ⟨c,hc⟩ := coded_jobs 17 e
  refine ⟨⌈c⌉₊+1+(⌈(b:ℝ)⌉₊+1),?_⟩
  intro p n N ε S A I Z _ _ _ _ P V μ hμ hn hN hi hs ha hz he he' h
  have hQ := (one_le_div he).mpr he'
  have hy := labels_bound V p hn hN hi hs ha hz he he'
  have hw := hb p n N (1/ε) ε S A I Z P V μ hμ hn hN hi hz he le_rfl hQ h
  unfold codedBatch
  exact batch_bound (b := b) hn hN hQ (hc p n N _ _ hn hN hQ h hy) hw

end
end IntervalSums.Signed.Gram.Candidates
