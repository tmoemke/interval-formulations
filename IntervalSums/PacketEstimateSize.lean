/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpandedSize
public import IntervalSums.GridWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the columns of the installed packet catalogue

The polynomial base used for the ordinary tuple count includes the
resolution parameter. Absorbing this factor in the exponential term
recovers a bound in the input size alone, even for short words.
-/
namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

def enlarged (N : ℕ) (Q : ℝ) : ℕ := max (N+32) ⌈Q⌉₊

theorem enlarged_spec (N : ℕ) (Q : ℝ) :
    N+32 ≤ enlarged N Q ∧ Q ≤ enlarged N Q :=
  ⟨le_max_left .., (Nat.le_ceil Q).trans (Nat.cast_le.mpr (le_max_right ..))⟩

theorem enlarged_le {N : ℕ} (p : Exponent) (n : ℕ) {Q : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q) :
    (enlarged N Q : ℝ) ≤ (2:ℝ)^(7 * (Q * rate p n Q)) * N := by
  have hp := zero_lt_one.trans_le hQ
  have hr := rate_one p n hp
  have hq : Q ≤ Q * rate p n Q := le_mul_of_one_le_right hp.le hr
  have he : (32:ℝ)*Q ≤ (2:ℝ)^(7 * (Q * rate p n Q)) := by
    calc
      _ = (2:ℝ) ^ ((5:ℝ) + logTwo Q) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),exp_log hp]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [log_bound hp])
  apply le_trans _ (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [enlarged,Nat.cast_max,Nat.cast_add]
  push_cast
  apply _root_.max_le
  · linarith [mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) N)]
  linarith [Nat.ceil_lt_add_one hp.le, mul_le_mul_of_nonneg_left hN' hp.le]

theorem absorb_enlarged {N : ℕ} (p : Exponent) (n : ℕ) {Q : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (c d : ℕ) :
    (2:ℝ)^(c * (Q * rate p n Q)) * (enlarged N Q : ℝ)^d ≤
      (2:ℝ)^((↑(c+7*d : ℕ):ℝ) * (Q * rate p n Q)) * (N:ℝ)^(c+7*d) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (enlarged_le p n hN hQ) d) (by positivity))
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_of_eq
    congr 1
    push_cast
    ring
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by omega)

end
end IntervalSums.Upper

namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)

def blankRaw : Choice P V (Size.memory m) → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)) :=
  fun _ _ _ => Raw.blank

def packetLayout :=
  (installed P V hε hε' μ hμ weighted hn 0 (blankRaw P V m M)).catalogue.layout
    (pick P V (Size.memory m) hε hε')

theorem packetLayout_fixed (α : I → ℝ) :
    (installed P V hε hε' μ hμ weighted hn α (blankRaw P V m M)).catalogue.layout
      (pick P V (Size.memory m) hε hε') =
      packetLayout P V hε hε' μ hμ weighted hn m M :=
  installed_fixed P V hε hε' μ hμ weighted hn α (blankRaw P V m M) 0

theorem packet_columns_bound (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
      (weighted : Bool) (hn : 0 < n),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      (Fintype.card (Program.Column P
        (packetLayout P V hε hε' μ hμ weighted hn (height a Q) (moment p n Q))) : ℝ) ≤
        (2:ℝ)^(C * (Q * rate p n Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := Size.all_positions a 16
  let d := C + Size.degree a + 1
  refine ⟨C+7*d,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ P V he he' μ hμ w hn hn₂ hn' hi hs ha hz hε hQ hb
  obtain ⟨hl,hu⟩ := enlarged_spec N Q
  have hh : N ≤ enlarged N Q := by omega
  have hc := hC p n (enlarged N Q) Q ε S A I Z P V
    (packetLayout P V he he' μ hμ w hn (height a Q) (moment p n Q))
    (by omega) hn₂ (by omega) (hi.trans hh) (hs.trans hh) (ha.trans hh) (hz.trans hh)
    he he' (hε.trans hu) hQ hu hb
  exact hc.trans (absorb_enlarged p n (hn₂.trans hn') hQ C d)

end
end IntervalSums.TurnRead.Physical
