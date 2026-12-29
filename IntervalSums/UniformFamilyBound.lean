/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamilySize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Number of compressed inequalities at the full physical moment
-/
namespace IntervalSums.Upper.Uniform
open Classical Finset Lower Mixed NamedKey NamedKey.GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {a m P n N u e : ℕ} {Ω V : Type} {Q : ℝ}

abbrev Table (F : GridFit.Family m P e Ω V (Skeleton n m e)) :=
  Column (zero_lt_one.trans (scale_gt n m)) (scale n m) (Location m e × Bool) F.Column

private theorem probes (e : ℕ) {B C : Type} [Fintype B] [Finite C] (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (a : ℕ) (hb : Fintype.card B ≤ 16*e*(height a Q+1)^3) :
    (Nat.card (Column (zero_lt_one.trans (scale_gt n (height a Q))) (scale n (height a Q))
      B C) : ℝ) ≤
      (2:ℝ)^(↑⌈factor (16*e) a * 13⌉₊ * generalTarget N Q) * Nat.card C := by
  let m := height a Q
  letI := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply (column_size .infty hn hN hQ (le_refl _) B C hb).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  obtain ⟨h₁,_,h₃⟩ := general_parts (hn.trans hN) hQ
  have ht : target .infty n N Q ≤ 13 * generalTarget N Q := by
    unfold target
    linarith [infty_rate hn hN hQ]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans h₁))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by unfold factor cost; positivity)

private theorem scale_card {C j : ℕ} {x : ℕ} (hu : (u:ℝ) ≤ C * generalTarget N Q)
    (hx : x ≤ 2^(j*u)) :
    (x:ℝ) ≤ (2:ℝ)^((↑(j*C : ℕ):ℝ)*generalTarget N Q) := by
  apply ((Nat.cast_le (α := ℝ)).mpr hx).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

private theorem combine {i j : ℕ} {x y T : ℝ} (hy : 0 ≤ y)
    (ha : x ≤ (2:ℝ)^(i*T)) (hb : y ≤ (2:ℝ)^(j*T)) :
    x*y ≤ (2:ℝ)^((↑(i+j : ℕ):ℝ)*T) := by
  rw [Nat.cast_add,add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul ha hb hy (by positivity)

private theorem total {i j : ℕ} {x y : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hx : x ≤ (2:ℝ)^(i*generalTarget N Q)) (hy : y ≤ (2:ℝ)^(j*generalTarget N Q)) :
    x+y ≤ (2:ℝ)^((↑(i+j+1 : ℕ):ℝ)*(Q*logTwo (2*Q))) * (N:ℝ)^(i+j+1) := by
  let T := generalTarget N Q
  have ht : 1 ≤ T := (general_parts hN hQ).1
  have fit (k : ℕ) (hk : k ≤ i+j) :
      (2:ℝ)^(k*T) ≤ (2:ℝ)^((↑(i+j : ℕ):ℝ)*T) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (zero_le_one.trans ht))
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (add_le_add (hx.trans (fit i (by omega))) (hy.trans (fit j (by omega)))).trans
  rw [← mul_two]
  calc
    _ ≤ (2:ℝ)^((↑(i+j+1 : ℕ):ℝ)*T) := by
      rw [Nat.cast_add (m := i+j),Nat.cast_one,add_mul,one_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) ht)
        (by positivity)
    _ = _ := by
      rw [show T = Q*logTwo (2*Q) + logTwo N from rfl,mul_add,
        Real.rpow_add (by norm_num : (0:ℝ)<2),mul_comm _ (logTwo N),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),exp_log hn]

private theorem slacks {Z : Type} [Fintype Z] (R : Resources n m P N Q u)
    (hz : Fintype.card Z ≤ N) :
    Nat.card (Z × Bool × Fin (Full.cap m)) ≤ 2^(4*u) := by
  have hh := (enlarged_spec N Q).1.trans R.input
  have hm := Nat.lt_two_pow_self (n := m)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) R.grid
  have hp := R.pos
  have hz' : Fintype.card Z ≤ 2^u := by omega
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α := Z),
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,show 4*u = u+3*u by omega,pow_add]
  apply Nat.mul_le_mul hz'
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u+2 ≤ 3*u))
  rw [Full.cap,pow_add]
  omega

theorem table_size (a e : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (X : Instance n A S I Z) (W : Scale.Reduction n (Scale.scales X) ε)
      (F : GridFit.Family (height a Q) (moment .infty n Q) e
        (AcceptedWord X × Fin (2^W.H)) (TurnRead.Choice X W (Size.memory (height a Q)))
        (Skeleton n (height a Q) e)),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 0 < ε → ε ≤ 1 → 1/ε ≤ Q → 1 ≤ Q →
      (Nat.card (Program.Compact (height a Q) Z (Table F)) : ℝ) ≤
        (2:ℝ)^(C * (Q * logTwo (2*Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := general_resources a
  obtain ⟨K,hK⟩ := skeleton_size a e
  refine ⟨⌈factor (16*e) a * 13⌉₊ + (Size.degree a*C + K + 2*e*C) + 4*C + 1,?_⟩
  intro n N Q ε S A I Z _ _ _ _ X W F hn hN hi hs ha hz he he' hε hQ
  obtain ⟨u,hu,R⟩ := hC n N Q hn hN hQ
  obtain ⟨hl,hr⟩ := enlarged_spec N Q
  have hm := Size.grid (a := a) (by omega : 2 ≤ enlarged N Q) hQ hr
  have hx := Size.ordinary W (by omega : 32 ≤ enlarged N Q) (by omega) (by omega)
    (by omega) (by omega) he he' (hε.trans hr) hm
  have hv := hx.trans (Nat.pow_le_pow_left R.input _)
  rw [← Nat.card_eq_fintype_card,← pow_mul,Nat.mul_comm u] at hv
  have h₁ := scale_card hu hv
  have h₂ := hK n N Q hn hN hQ
  have h₃ := scale_card (j := 2*e) hu (le_refl _)
  have hc := (Nat.cast_le (α := ℝ)).mpr (F.count R)
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  have hb := hc.trans (combine (Nat.cast_nonneg _) (combine (Nat.cast_nonneg _) h₁ h₂) h₃)
  have hl' := location_bound (height a Q) e
  rw [Nat.card_eq_fintype_card] at hl'
  have ht := (probes e (C := F.Column) hn hN hQ a hl').trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [Program.Compact,Nat.card_sum,Nat.cast_add]
  apply total (hn.trans hN) hQ _ (scale_card hu (slacks R hz))
  exact ht.trans (combine (by positivity) le_rfl le_rfl)

end
end IntervalSums.Upper.Uniform
