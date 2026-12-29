/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformResources

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the optional header tags and exponents at full moment
-/
namespace IntervalSums.Upper.Uniform
open Classical Finset Lower Mixed
noncomputable section

abbrev Location (m e : ℕ) :=
  Fin (NamedKey.ExpandedPositions.width e m) × Fin (Full.cap m)

abbrev Stub (n m : ℕ) :=
  ShortHeader.Tag m × (Fin (Packets.digits n) × Fin (Packets.digits n)) × Fin 5

abbrev Skeleton (n m e : ℕ) := Location m e → Option (Stub n m)


theorem locations (m e : ℕ) : Nat.card (Location m e) = 8*e*(m+1)^3 := by
  rw [Location,Nat.card_prod,Nat.card_fin,Nat.card_fin,
    NamedKey.ExpandedPositions.width,Full.cap]
  ring

theorem location_bound (m e : ℕ) :
    Nat.card (Location m e × Bool) ≤ 16*e*(m+1)^3 := by
  rw [Nat.card_prod,locations,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  exact le_of_eq (by ring)

private theorem stub_count (n m : ℕ) :
    Fintype.card (Option (Stub n m)) ≤
      2^(2 * Nat.clog 2 (Packets.digits n) + 10*(m+1) + 7) := by
  let K := Full.cap m
  let L := Nat.clog 2 (Packets.digits n)
  have hd : Packets.digits n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hx : Fintype.card (Stub n m) ≤ 2^(K+(4*K+1+2)+(L+L+3)) := by
    simp only [Stub,ShortHeader.Tag,Fintype.card_prod,Fintype.card_fin,pow_add]
    rw [← pow_add 2 (4*K) 1]
    exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (by decide)))
      (Nat.mul_le_mul (Nat.mul_le_mul hd hd) (by decide))
  rw [Fintype.card_option]
  apply (Nat.add_le_add_right hx 1).trans
  apply Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ?_)
  unfold K Full.cap L
  omega


private theorem stub_cost {L x T G : ℝ} (e : ℕ) (hx : 1 ≤ x)
    (hL : L^2 ≤ 48*T) (h₆ : x^6 ≤ G*T) :
    (2*L + 10*x + 7) * (8*e*x^3) ≤ (8*e*(48+18*G))*T := by
  rw [← mul_assoc, mul_right_comm, mul_comm _ (8*(e:ℝ)),
    mul_assoc (8*e : ℝ) (48+18*G)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₃ := pow_le_pow_right₀ hx (by decide : 3 ≤ 6)
  have h₄ := pow_le_pow_right₀ hx (by decide : 4 ≤ 6)
  linarith [sq_nonneg (L-x^3)]

theorem skeleton_size (a e : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      (Nat.card (Skeleton n (height a Q) e) : ℝ) ≤
        (2:ℝ)^(C * generalTarget N Q) := by
  refine ⟨8*e*(48+18*(13^6 * 2^(a+1))),?_⟩
  intro n N Q hn hN hQ
  let m := height a Q
  have hc : Nat.card (Skeleton n m e) ≤
      2^((2 * Nat.clog 2 (Packets.digits n) + 10*(m+1) + 7) * (8*e*(m+1)^3)) := by
    rw [Skeleton,Nat.card_fun,locations,Nat.card_eq_fintype_card (α := Option (Stub n m)),
      pow_mul 2 _ (8*e*(m+1)^3)]
    exact Nat.pow_le_pow_left (stub_count n m) (8*e*(m+1)^3)
  apply ((Nat.cast_le (α := ℝ)).mpr hc).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast

  apply stub_cost e (by simp)
  · have hl := (Nat.cast_le (α := ℝ)).mpr
      (ShortHeader.square_clog (show 0 < Packets.digits n from Nat.succ_pos _))
    push_cast at hl
    obtain ⟨h₁,_,h₃⟩ := general_parts (hn.trans hN) hQ
    linarith [NamedKey.digits_bound hn hN]
  · have hp := polylog 6 (one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 2))
    rw [log_dyadic,add_comm 1 (m:ℝ)] at hp
    norm_num at hp
    apply hp.trans
    have hg : (2:ℝ)^m ≤ 2^(a+1)*generalTarget N Q := general_grid a (hn.trans hN) hQ
    linarith

end
end IntervalSums.Upper.Uniform
