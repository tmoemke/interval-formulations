/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketForm
public import IntervalSums.PacketSignedSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the common signed formulation

The direct records and the ordinary packet catalogue are charged to the
same exponential scale. The affine equation indices also include all
exposed coordinates and one constant field.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem combine_size {n N i j z c d : ℕ} {R x y : ℝ} (hN : 2 ≤ N)
    (hn : n ≤ N) (hi : i ≤ N) (hj : j ≤ N) (hz : z ≤ N) (hR : 0 ≤ R)
    (hx : x ≤ (2:ℝ)^(c * R) * (N:ℝ)^c)
    (hy : y ≤ (2:ℝ)^(d * R) * (N:ℝ)^d) :
    x + y + (i*2+z : ℝ) + (n*j+z : ℝ) + 1 ≤
      (2:ℝ)^((↑(c+d+5 : ℕ):ℝ) * R) * (N:ℝ)^(c+d+5) := by
  let k := c+d+2
  let W := (2:ℝ)^((↑(k+3 : ℕ):ℝ) * R) * (N:ℝ)^k
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc (a : ℕ) (ha : a ≤ k) : (2:ℝ)^(a * R) * (N:ℝ)^a ≤ W :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hR))
      (pow_le_pow_right₀ hN₁ ha) (by positivity) (by positivity)
  have hs : (N:ℝ)^2 ≤ W := by
    apply (pow_le_pow_right₀ hN₁ (show 2 ≤ k by unfold k; omega)).trans
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))
  have hs₁ := (show (N:ℝ) ≤ (N:ℝ)^2 by simpa using pow_le_pow_right₀ hN₁ (by decide : 1 ≤ 2)).trans hs

  have hs₂ (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) : (a:ℝ)*b ≤ W := by
    refine le_trans ?_ hs
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (by positivity) (by positivity)
  have hz' := ((Nat.cast_le (α := ℝ)).mpr hz).trans hs₁
  have hw : 1 ≤ W := hN₁.trans hs₁
  have h₈ : (8:ℝ) ≤ (N:ℝ)^3 := by
    exact_mod_cast ((by decide : 8 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hN 3))
  change _ ≤ (2:ℝ)^((↑(k+3 : ℕ):ℝ) * R) * (N:ℝ)^(k+3)
  rw [pow_add _ k,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₈ (zero_le_one.trans hw))
  have hi' := hs₂ i 2 hi hN
  norm_num at hi'
  linarith only [hx.trans (hc c (by unfold k; omega)),hy.trans (hc d (by unfold k; omega)),
    hi',hs₂ n j hn hj,hz',hw]

private theorem fields_count {n : ℕ} {C D E I A Z : Type}
    [Fintype I] [Fintype A] [Fintype Z] [Fintype C] [Finite D] [Finite E] :
    (Nat.card (Signed.Fields (C ⊕ D ⊕ E ⊕ ((I × Bool) ⊕ Z)) (Signed.axes n A Z)) : ℝ) =
      Fintype.card C + ((Nat.card D : ℝ) + Nat.card E) +
      (Fintype.card I * 2 + Fintype.card Z : ℝ) +
      (n * Fintype.card A + Fintype.card Z : ℝ) + 1 := by

  have opt (X : Type) [Finite X] : Nat.card (Option X) = Nat.card X + 1 := by
    letI := Fintype.ofFinite X
    simp [Nat.card_eq_fintype_card]
  simp only [Signed.Fields,Signed.axes,opt,Nat.card_sum,Nat.card_prod,Nat.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [Nat.card_eq_fintype_card (α := I),Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := Z), Nat.card_eq_fintype_card (α := C),
    Nat.card_eq_fintype_card (α := A), Fintype.card_bool]
  push_cast
  ring


set_option maxHeartbeats 600000 in
theorem joint_equations_bound (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
      (weighted : Bool) (hn : 0 < n),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      (Nat.card (Signed.Fields
          (JointColumns P V hε hε' μ hμ weighted hn (height a Q) (moment p n Q))
          (Signed.axes n A Z)) : ℝ) ≤
        (2:ℝ)^(C * (Q * rate p n Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := packet_columns_bound a
  obtain ⟨D,hD⟩ := Direct.size a
  let d := D + 6*(a+2) + 10
  refine ⟨C + (D+7*d) + 5,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ P V he he' μ hμ w hn hn₂ hn' hi hs ha hz hε hQ hb
  obtain ⟨hl,hu⟩ := enlarged_spec N Q
  have hh : N ≤ enlarged N Q := by omega
  have hN := hn₂.trans hn'
  have hx := hC p n N Q ε S A I Z P V he he' μ hμ w hn hn₂ hn' hi hs ha hz hε hQ hb
  have hd := hD p n (enlarged N Q) Q ε S A I Z P V μ hμ w
    (by omega) hn₂ (by omega) (hi.trans hh) (hz.trans hh) he (hε.trans hu) hQ hu hb
  have hy := hd.trans (absorb_enlarged p n hN hQ D d)
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hR : 0 ≤ Q * rate p n Q := mul_nonneg (zero_le_one.trans hQ) (zero_le_one.trans hr)
  unfold JointColumns Program.AugmentedColumn Direct.Extra
  rw [fields_count]
  exact combine_size hN hn' hi ha hz hR hx hy

private theorem columns_le_fields (B F : Type) [Fintype B] [Fintype F] :
    (Nat.card B : ℝ) ≤ Nat.card (Signed.Fields B F) := by
  simp [Nat.card_eq_fintype_card,Signed.Fields]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem joint_columns_bound (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
      (weighted : Bool) (hn : 0 < n),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      (Nat.card (JointColumns P V hε hε' μ hμ weighted hn (height a Q) (moment p n Q)) : ℝ) ≤
        (2:ℝ)^(C * (Q * rate p n Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := joint_equations_bound a
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ P V he he' μ hμ w hn hn₂ hn' hi hs ha hz hε hQ hb
  apply le_trans _ (hC p n N Q ε S A I Z P V he he' μ hμ w hn hn₂ hn' hi hs ha hz hε hQ hb)
  exact columns_le_fields _ _

end
end IntervalSums.TurnRead.Physical
