/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutArcLP
public import IntervalSums.UpperParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Row counts in the notation of Theorem 11

The estimates use the same binary logarithm as Theorem 1. The input
parameter N can be any upper bound on the number of slots, the number
of queries, the number of arc labels and the number of cuts including
zero. We count the extra mean-price inequality even on the uniform
branch, where we can omit it.
-/

namespace IntervalSums.CutSize
open Lower CutParameters CutLocal Mixed
noncomputable section

/-- The factor other than the dimension and reciprocal accuracy in the
finite-exponent estimate before comparing it with the uniform estimate. -/
def term (d P : ℕ) (Q : ℝ) : ℝ := P * logTwo (2*Q) + logTwo (2*d)

/-- The minimum in the exponent. The maximum norm always uses the
uniform branch. -/
def factor (N d : ℕ) (p : Exponent) (Q : ℝ) : ℝ :=
  match p with
  | .one => min (term d 1 Q) (logTwo N)
  | .finite x _ => min (term d ⌈x⌉₊ Q) (logTwo N)
  | .infty => logTwo N

def bound (N d : ℕ) (Q t : ℝ) : ℝ := (N:ℝ) ^ (3335 * (d * Q * t))

variable {N d P u m B : ℕ} {ε Q t : ℝ}

theorem log_one {x : ℝ} (h : 2 ≤ x) : 1 ≤ logTwo x :=
  Upper.log_two.symm.le.trans (Upper.log_mono (by norm_num) h)

theorem log_input (hN : 2 ≤ N) : 1 ≤ logTwo N := log_one (by exact_mod_cast hN)

theorem log2_le {x : ℝ} (hx : 1 ≤ x) (hu : (u:ℝ) ≤ x) : (u.log2:ℝ) ≤ logTwo x := by
  rcases eq_or_ne u 0 with rfl | h
  · simpa using Upper.log_nonneg hx
  have hw : (2:ℝ)^u.log2 ≤ u := by exact_mod_cast Nat.log2_self_le h
  exact (Upper.log_dyadic _).symm.le.trans (Upper.log_mono (by positivity) (hw.trans hu))

theorem height_le (hN : 2 ≤ N) (hu : u ≤ N) : (height u:ℝ) ≤ 2 * logTwo N := by
  have h := log2_le (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
    (show (u:ℝ) ≤ N by exact_mod_cast hu)
  unfold height
  push_cast
  linarith [log_input hN]

theorem precision_le (hε : 0 < ε) (h1 : ε ≤ 1) :
    (resolution ε:ℝ) ≤ 4 * logTwo (2*(1/ε)) := by
  have h : (2:ℝ)^resolution ε ≤ 2^3 * (2*(1/ε)) :=
    (resolution_upper hε h1).le.trans_eq (by ring)
  have he := Upper.log_mono (by positivity) h
  rw [Upper.log_dyadic,Upper.log_mul (by positivity) (by positivity),Upper.log_dyadic] at he
  have hq := (one_le_div hε).mpr h1
  linarith [log_one (show 2 ≤ 2*(1/ε) by linarith)]

theorem term_one (hd : 1 ≤ d) (hQ : 1 ≤ Q) : 1 ≤ term d P Q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq := log_one (show 2 ≤ 2*Q by linarith)
  exact (log_one (show (2:ℝ) ≤ 2*d by linarith)).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by linarith)))

theorem factor_one (hN : 2 ≤ N) (hd : 1 ≤ d) (hQ : 1 ≤ Q) (p : Exponent) :
    1 ≤ factor N d p Q := by
  cases p with
  | one | finite => exact le_min (term_one hd hQ) (log_input hN)
  | infty => exact log_input hN


private theorem per_level (hd : 1 ≤ d) (hP : 0 < P) (hε : 0 < ε) (h1 : ε ≤ 1) :
    7 + ((resolution ε:ℝ) * (P+1) + height d) ≤ 16 * term d P (1/ε) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hQ := (one_le_div hε).mpr h1
  have hq := log_one (show 2 ≤ 2*(1/ε) by linarith)
  have he : (resolution ε:ℝ) * (P+1) ≤ 4 * logTwo (2*(1/ε)) * (2*P) :=
    mul_le_mul (precision_le hε h1) (by linarith) (by positivity) (by linarith)
  have hl : (height d:ℝ) ≤ logTwo (2*d) := by
    rw [Upper.log_mul (by norm_num) (by positivity),Upper.log_two]
    unfold height
    push_cast
    linarith [log2_le hd' (le_refl (d:ℝ))]
  have ht := term_one (P := P) hd hQ
  unfold term at ht ⊢
  linarith [log_one (show (2:ℝ) ≤ 2*d by linarith)]

theorem rank_le (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hP : 0 < P) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (rankBound m d (height u) (resolution ε) P:ℝ) ≤
      52 * logTwo N * term d P (1/ε) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
  have hm2 := log2_le (show (1:ℝ) ≤ 2*N by linarith)
    (show ((2*m:ℕ):ℝ) ≤ 2*N by push_cast; linarith)
  rw [Upper.log_mul (by norm_num) (by positivity),Upper.log_two] at hm2
  have hL := log_input hN
  have ht := term_one (P := P) hd ((one_le_div hε).mpr h1)
  have hh := height_le hN hu
  have hw := mul_le_mul (show (height u:ℝ)+1 ≤ 3 * logTwo N by linarith)
    (per_level hd hP hε h1) (by positivity) (by linarith)
  unfold rankBound
  push_cast
  linarith [le_mul_of_one_le_right (show 0 ≤ logTwo N by linarith) ht]


theorem full_rank_le (hN : 2 ≤ N) (hu : u ≤ N) :
    (((height u+1)*height u:ℕ):ℝ) ≤ 52 * logTwo N * logTwo N := by
  have hh := height_le hN hu
  have hL := log_input hN
  push_cast
  calc
    _ ≤ 3 * logTwo N * (2 * logTwo N) :=
      mul_le_mul (by linarith) hh (by positivity) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg (logTwo N)]

/-- Per-coordinate index length. -/
def Digits (N B : ℕ) (Q t : ℝ) : Prop :=
  (B:ℝ) ≤ 1664 * Q * logTwo N * t

theorem digits_of_rank {R : ℕ}
    (hε : 0 < ε) (hB : (B:ℝ) ≤ 32/ε * R) (hR : (R:ℝ) ≤ 52 * logTwo N * t) :
    Digits N B (1/ε) t :=
  hB.trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq (by ring))

theorem digits_uniform (hN : 2 ≤ N) (hu : u ≤ N)
    (hε : 0 < ε) (hB : (B:ℝ) ≤ 32/ε * (height u+1:ℝ) * height u) :
    Digits N B (1/ε) (logTwo N) := by
  apply digits_of_rank hε _ (full_rank_le hN hu)
  push_cast
  rwa [← mul_assoc]

theorem digits_best (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hP : 0 < P) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hB : (B:ℝ) ≤ 32/ε * (min (rankBound m d (height u) (resolution ε) P)
      ((height u+1)*height u):ℕ)) :
    Digits N B (1/ε) (min (term d P (1/ε)) (logTwo N)) := by
  refine digits_of_rank hε hB ?_
  rw [Nat.cast_min,mul_min_of_nonneg _ _ (by linarith [log_input hN])]
  exact min_le_min (rank_le hN hu hm hd hP hε h1) (full_rank_le hN hu)


theorem digits_signed (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hε : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (CutPaths.bits m d (height u) (resolution ε) (ε/4)) (1/ε)
      (term d 1 (1/ε)) := by
  apply digits_of_rank hε _ (rank_le hN hu hm hd (show 0 < 1 by decide) hε h1)
  simpa only [pow_one] using finite_bits m d (height u) 1 hε h1

theorem signed_term (hd : 1 ≤ d) (hQ : 1 ≤ Q) :
    term d 1 Q ≤ 2 * logTwo (2*d*Q) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold term
  push_cast
  rw [Upper.log_mul (show (0:ℝ) < 2*d by positivity) (show 0 < Q by linarith),
    Upper.log_mul (by norm_num) (show 0 < Q by linarith),
    Upper.log_mul (by norm_num) (show (0:ℝ) < d by linarith)]
  linarith [Upper.log_nonneg hd', Upper.log_nonneg hQ]


/-- Include an exact prefix in the bit count, and pay for all coordinates. -/
theorem state_exponent (hN : 2 ≤ N) (hu : u ≤ N)
    (hQ : 1 ≤ Q) (ht : 1 ≤ t) (hB : Digits N B Q t) :
    ((d*(height u + B):ℕ):ℝ) ≤ logTwo N * (1666 * (d*Q*t)) := by
  have hh := height_le hN hu
  have hL : 0 ≤ logTwo N := by linarith [log_input hN]
  have hw := le_mul_of_one_le_right hL (one_le_mul_of_one_le_of_one_le hQ ht)
  unfold Digits at hB
  push_cast
  calc
    _ ≤ d * (1666 * logTwo N * (Q*t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Count actual state labels, with empty coordinate types allowed. -/
theorem states (C : Type) [Fintype C] [DecidableEq C] (hN : 2 ≤ N) (hu : u ≤ N)
    (hQ : 1 ≤ Q) (ht : 1 ≤ t) (hB : Digits N B Q t) :
    (Fintype.card (State C u B):ℝ) ≤
      (N:ℝ) ^ (1666 * (Fintype.card C*Q*t)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [card_state]
  apply (Nat.cast_le.mpr (state_count u B (Fintype.card C))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (state_exponent hN hu hQ ht hB)).trans_eq
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Upper.exp_log hN']


private theorem budget {x e : ℝ} (hx : 2 ≤ x) (he : 1 ≤ e) :
    x * (x * (x ^ (1666 * e))^2) + 1 ≤ x ^ (3335 * e) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have ha := Real.one_le_rpow hx1 (show 0 ≤ 1666*e by linarith)
  have hc : 1 ≤ x * (x * (x ^ (1666 * e))^2) :=
    one_le_mul_of_one_le_of_one_le hx1
      (one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ ha))
  calc
    _ ≤ 2 * (x * (x * (x ^ (1666 * e))^2)) := by linarith
    _ ≤ x * (x * (x * (x ^ (1666 * e))^2)) :=
      mul_le_mul_of_nonneg_right hx (by linarith)
    _ = x ^ ((3:ℕ) + (1666 * e) * (2:ℕ)) := by
      rw [Real.rpow_add hx0,Real.rpow_natCast, Real.rpow_mul_natCast hx0.le]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)

/-- Nonnegativity on every expanded arc, including forbidden arcs, plus
one inequality for the mean price. -/
theorem rows (G C : Type) [Fintype G] [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ}
    (hN : 2 ≤ N) (hu : u ≤ N) (hn : n+1 ≤ N) (hG : Fintype.card G ≤ N)
    (hQ : 1 ≤ Q) (ht : 1 ≤ t) (hB : Digits N B Q t) :
    (Fintype.card (Fin (n+1) × Edge G C u B):ℝ) + 1 ≤ bound N (Fintype.card C) Q t := by
  have hd : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have he := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hQ) ht
  rw [Fintype.card_prod, Fintype.card_fin, card_edge, ← card_state,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  apply le_trans _ (budget (show (2:ℝ) ≤ N by exact_mod_cast hN) he)
  exact add_le_add_left (mul_le_mul (Nat.cast_le.mpr hn)
    (mul_le_mul (Nat.cast_le.mpr hG)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (states C hN hu hQ ht hB) _)
      (by positivity) (by positivity)) (by positivity) (by positivity)) _

end
end IntervalSums.CutSize
