/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCounterLower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relative estimates of uncapped counts at one cut

For every fixed real factor c ≥ 1 we use a single stream. One slot of each
block is full, and successive blocks have geometrically decreasing slot
lengths. The two possible suffix counts at the start of a slot have disjoint
relative accuracy intervals. The comparison decoder of CutCounterLower can
therefore use any estimate within the prescribed factor.

The simultaneous bound uses one state per stream. The distributional
bounds allow a different probability law on states for every stream.
-/

namespace IntervalSums.CutRelative
open Finset Comparison Flow CutCounters
open CutCounterLower (Slots Reader prepend prepend_before prepend_after
  error error_nonneg width_of_moment width_of_uniform integer_moment_of_real)

variable {k s B : ℕ} {S : Type} {c : ℝ}

/-- The number of events strictly after block t. -/
def later (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => B^t + later B t

theorem later_succ (B t : ℕ) : later B (t+1) = B * later B t + 1 := by
  induction t with
  | zero => simp [later]
  | succ t ih =>
    rw [later, pow_succ]
    conv_rhs => rw [later]
    rw [ih]
    ring

/-- Block k has 2^s slots, each of length B^k. -/
def stream (B : ℕ) : (k : ℕ) → Slots k s → ℕ → Bool
  | 0, _ => fun _ => false
  | k+1, x =>
    prepend (2^s * B^k) ((x (Fin.last k)).val * B^k) (B^k)
      (stream B k fun j => x j.castSucc)

def lastCut (B s k : ℕ) := 2^s * later B k

theorem lastCut_succ (B s k : ℕ) :
    lastCut B s (k+1) = 2^s * B^k + lastCut B s k := by
  rw [lastCut, later, Nat.mul_add, lastCut]

/-- Row (j,a) consists of all positions after this cut up to lastCut. -/
def start (B s : ℕ) : (k : ℕ) → Fin k → Number s → ℕ
  | 0, j, _ => Fin.elim0 j
  | k+1, j, a => Fin.lastCases (motive := fun _ => ℕ)
    (a.val * B^k) (fun r => 2^s * B^k + start B s k r a) j

theorem start_lt (hB : 0 < B) (j : Fin k) (a : Number s) :
    start B s k j a < lastCut B s k := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [start, Fin.lastCases_last, lastCut_succ]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a.isLt (Nat.pow_pos hB))
        (Nat.le_add_right ..)
    · rw [start, Fin.lastCases_castSucc, lastCut_succ]
      exact Nat.add_lt_add_left (ih r) _

theorem slot_end_le (a : Number s) (w : ℕ) :
    a.val * w + w ≤ 2^s * w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ a.isLt

theorem total_events (B : ℕ) (x : Slots k s) :
    prefixCount (stream B k x) (lastCut B s k) = later B k := by
  induction k with
  | zero => simp [lastCut, later, prefixCount]
  | succ k ih =>
    rw [lastCut_succ, stream, prepend_after _ (slot_end_le _ _), ih, later]

/-- No stride and no cap enter these counts. -/
def raw (B : ℕ) (x : Slots k s) (j : Fin k) (a : Number s) : ℕ :=
  prefixCount (stream B k x) (lastCut B s k) -
    prefixCount (stream B k x) (start B s k j a)

theorem raw_eq (B : ℕ) (x : Slots k s) (j : Fin k) (a : Number s) :
    raw B x j a = if a ≤ x j then B * later B j.val + 1 else later B j.val := by
  unfold raw
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [total_events, stream, start, Fin.lastCases_last,
        prepend_before _ _ _ (Nat.mul_le_mul_right _ a.isLt.le), Fin.val_last]
      split
      · next h =>
        have hm := Nat.mul_le_mul_right (B^k) (Fin.le_def.mp h)
        rw [Nat.sub_eq_zero_of_le hm, Nat.min_zero, Nat.sub_zero, later_succ]
      · next h =>
        have hl : (x (Fin.last k)).val + 1 ≤ a.val := lt_of_not_ge h
        have hm := Nat.mul_le_mul_right (B^k) hl
        rw [Nat.succ_mul] at hm
        rw [min_eq_left (by omega), later, Nat.add_sub_cancel_left]
    · rw [lastCut_succ, stream, start, Fin.lastCases_castSucc,
        prepend_after _ (slot_end_le _ _), prepend_after _ (slot_end_le _ _), Fin.val_castSucc,
        Nat.add_sub_add_left]
      exact ih (fun i => x i.castSucc) r

noncomputable section

def base (c : ℝ) : ℕ := ⌈c^2⌉₊ + 1

theorem base_gt (c : ℝ) : c^2 < (base c : ℝ) := by
  rw [base, Nat.cast_add, Nat.cast_one]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

theorem two_le_base (hc : 1 ≤ c) (hb : c^2 < (B : ℝ)) : 2 ≤ B := by
  have ht : (1 : ℝ) < B := lt_of_le_of_lt (one_le_pow₀ hc) hb
  exact_mod_cast ht

/-- Zero must be estimated exactly. -/
def Within (c : ℝ) (n : ℕ) (y : ℝ) : Prop := n / c ≤ y ∧ y ≤ c * n

theorem separated (hc : 1 ≤ c) (hb : c^2 < (B : ℝ)) (m : ℕ) :
    c * m < ((B * m + 1 : ℕ) : ℝ) / c := by
  rw [lt_div_iff₀ (zero_lt_one.trans_le hc), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  calc
    _ = c^2 * m := by ring
    _ ≤ (B : ℝ) * m := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)
    _ < _ := lt_add_one _

abbrev Estimate (S : Type) (k s : ℕ) := S → Fin k → Number s → ℝ

def decode (B : ℕ) (c : ℝ) (R : Estimate S k s) : Reader S k s :=
  fun q j a => decide (c * later B j.val < R q j a)

theorem decode_ok (hc : 1 ≤ c) (hb : c^2 < (B : ℝ)) (R : Estimate S k s)
    (x : Slots k s) (q : S) (j : Fin k) (a : Number s)
    (h : Within c (raw B x j a) (R q j a)) :
    decode B c R q j a = decide (a ≤ x j) := by
  rw [decode, decide_eq_decide]
  rw [raw_eq] at h
  split at h
  · next ha => exact iff_of_true ((separated hc hb _).trans_le h.1) ha
  · next ha => exact iff_of_false (not_lt_of_ge h.2) ha

/-- A common state that answers all rows of a stream within the factor
determines each occupied slot. This also applies if the state is obtained
by choosing any point of a positive-probability simultaneous success event. -/
theorem simultaneous [Fintype S] (hc : 1 ≤ c) (hb : c^2 < (B : ℝ)) (R : Estimate S k s)
    (hw : ∀ x : Slots k s, ∃ q, ∀ j a, Within c (raw B x j a) (R q j a)) :
    2 ^ (s*k) ≤ Fintype.card S := by
  choose q hq using hw
  have inj : Function.Injective q := by
    intro x y he
    funext j
    have same (a : Number s) : a ≤ x j ↔ a ≤ y j := by
      have hx := decode_ok hc hb R x (q x) j a (hq x j a)
      have hy := decode_ok hc hb R y (q y) j a (hq y j a)
      rw [he, hy, decide_eq_decide] at hx
      exact hx.symm
    exact le_antisymm ((same _).mp le_rfl) ((same _).mpr le_rfl)
  simpa only [Slots, Number, Fintype.card_fun, Fintype.card_fin, ← pow_mul] using
    Fintype.card_le_of_injective q inj

instance (c : ℝ) (n : ℕ) (y : ℝ) : Decidable (Within c n y) :=
  inferInstanceAs (Decidable ((n:ℝ) / c ≤ y ∧ y ≤ c*n))

/-- The probability of a failed relative estimate in one row. -/
def relativeError (B : ℕ) (c : ℝ) (R : Estimate S k s) (x : Slots k s) (L : Law S)
    (j : Fin k) (a : Number s) : ℝ :=
  L.avg fun q => if Within c (raw B x j a) (R q j a) then 0 else 1

theorem error_le_relativeError (hc : 1 ≤ c) (hb : c^2 < (B : ℝ)) (R : Estimate S k s)
    (x : Slots k s) (L : Law S) (j : Fin k) (a : Number s) :
    error (decode B c R) x L j a ≤ relativeError B c R x L j a := by
  apply L.avg_mono
  intro i _
  by_cases h : Within c (raw B x j a) (R (L.draw i) j a)
  · rw [if_pos h, if_pos (decode_ok hc hb R x (L.draw i) j a h)]
  · rw [if_neg h]
    split <;> simp

/-- The normalized moment bound for an integral exponent. -/
theorem relative_width_moment [Fintype S] {p : ℕ} (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (hp : 0 < p) (hsp : s ≤ p)
    (R : Estimate S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, ∑ j, ∑ a, (8 * relativeError B c R x (L x) j a) ^ p ≤ (k : ℝ) * 2 ^ s) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  apply width_of_moment hp hsp (decode B c R) L hn
  intro x
  apply le_trans _ (he x)
  refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (error_nonneg _ _ _ _ _))
    (mul_le_mul_of_nonneg_left (error_le_relativeError hc hb R x _ j a) (by norm_num)) p

/-- Maximum row error (p = ∞). -/
theorem relative_width_uniform [Fintype S] (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (R : Estimate S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x j a, relativeError B c R x (L x) j a ≤ 1 / 8) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 :=
  width_of_uniform (decode B c R) L hn fun x j a =>
    (error_le_relativeError hc hb R x _ j a).trans (he x j a)

/-- Finite real exponent. We can take s = min k ⌊p⌋. -/
theorem relative_width_real [Fintype S] {p : ℝ} (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (hk : 0 < k) (hp : 1 ≤ p) (hs : s ≤ ⌊p⌋₊)
    (R : Estimate S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, (∑ j, ∑ a, relativeError B c R x (L x) j a ^ p) / ((k : ℝ) * 2 ^ s)
      ≤ (1 / 8 : ℝ) ^ p) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  have hq : 0 < ⌊p⌋₊ := Nat.le_floor (by simpa using hp)
  apply relative_width_moment hc hb hq hs R L hn
  intro x
  apply integer_moment_of_real hk hq (Nat.floor_le (zero_le_one.trans hp)) _ _ (he x)
  intro j a
  exact (error_nonneg (decode B c R) x (L x) j a).trans
    (error_le_relativeError hc hb R x _ j a)

/-- Exact length of the common domain of the intervals. -/
theorem lastCut_eq (hb : 2 ≤ B) (s k : ℕ) :
    lastCut B s k = 2^s * ((B^k-1)/(B-1)) := by
  have h : B^k + later B k = B * later B k + 1 := later_succ B k
  have h' : B^k - 1 = (B-1) * later B k := by
    rw [Nat.sub_mul, one_mul]
    omega
  rw [lastCut, h', Nat.mul_div_cancel_left _ (by omega)]

theorem later_bounds (hb : 2 ≤ B) (k : ℕ) :
    2^k ≤ 1 + later B k ∧ later B k < B^k := by
  induction k with
  | zero => simp [later]
  | succ k ih =>
    rw [later, pow_succ, pow_succ]
    have := Nat.pow_le_pow_left hb k
    have := Nat.mul_le_mul_left (B^k) hb
    omega

/-- The floor of log₂ of one plus the number of columns and rows. -/
def logSize (B k s : ℕ) := Nat.log 2 (1 + lastCut B s k + k * 2^s)

theorem logSize_bounds (hb : 2 ≤ B) (hs : s ≤ k) :
    k ≤ logSize B k s ∧ logSize B k s ≤ (B+1)*k := by
  obtain ⟨hl, hu⟩ := later_bounds hb k
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    unfold lastCut
    have := Nat.le_mul_of_pos_left (later B k) (Nat.two_pow_pos s)
    omega
  · have hrow : k * 2^s < 2 ^ ((B+1)*k) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right k (show 2 ≤ B+1 by omega)))
      rw [two_mul, pow_add]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos s))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
    have hwidth : lastCut B s k < 2 ^ ((B+1)*k) := calc
      _ < 2^s * B^k := Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos _)
      _ ≤ 2^k * (2^B)^k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add, show k+B*k = (B+1)*k by ring]
    have h : 1 + lastCut B s k + k * 2^s < 2^((B+1)*k + 1) := by
      rw [pow_succ]
      omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) h)

private theorem rescale {w : ℕ} (hb : 2 ≤ B) (h : 2^(k*k) ≤ w) :
    2 ^ (logSize B k k ^ 2) ≤ w ^ ((B+1)^2) := by
  calc
    _ ≤ 2 ^ (((B+1)*k)^2) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (logSize_bounds hb le_rfl).2 _)
    _ = (2^(k*k))^((B+1)^2) := by rw [mul_pow, mul_comm, sq k, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h _

/-- Simultaneous success forces at least (logSize / (B+1))² bits,
where logSize is the floor of log₂(N). -/
theorem simultaneous_log [Fintype S] (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (R : Estimate S k k)
    (hw : ∀ x : Slots k k, ∃ q, ∀ j a, Within c (raw B x j a) (R q j a)) :
    2 ^ (logSize B k k ^ 2) ≤ Fintype.card S ^ ((B+1)^2) :=
  rescale (two_le_base hc hb) (simultaneous hc hb R hw)

/-- Logarithmic form for the maximum row error. -/
theorem relative_width_uniform_log [Fintype S] (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (R : Estimate S k k) (L : Slots k k → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x j a, relativeError B c R x (L x) j a ≤ 1 / 8) :
    2 ^ (logSize B k k ^ 2) ≤ Fintype.card S ^ (8 * (B+1)^2) := by
  rw [pow_mul]
  exact rescale (two_le_base hc hb) (relative_width_uniform hc hb R L hn he)

/-- Logarithmic form for every finite real p ≥ 1 and every fixed base B > c².
The choice B = base c satisfies this hypothesis by base_gt. -/
theorem relative_width_real_log [Fintype S] {p : ℝ} (hc : 1 ≤ c) (hb : c^2 < (B : ℝ))
    (hk : 0 < k) (hp : 1 ≤ p) (hs : s = min k ⌊p⌋₊)
    (R : Estimate S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, (∑ j, ∑ a, relativeError B c R x (L x) j a ^ p) / ((k : ℝ) * 2 ^ s)
      ≤ (1 / 8 : ℝ) ^ p) :
    (2 : ℝ) ^ (min p (logSize B k s) * logSize B k s) ≤
      (Fintype.card S : ℝ) ^ (8 * (B+1)^2) := by
  have width := relative_width_real hc hb hk hp (show s ≤ ⌊p⌋₊ by omega) R L hn he
  have hB := two_le_base hc hb
  have ht : (logSize B k s : ℝ) ≤ (B+1 : ℝ) * k := by
    exact_mod_cast (logSize_bounds hB (show s ≤ k by omega)).2
  have ha : min p (logSize B k s) ≤ (B+1 : ℝ) * s := by
    rcases le_total k ⌊p⌋₊ with h|h
    · have hsk : s = k := hs.trans (min_eq_left h)
      exact (min_le_right _ _).trans (by rw [hsk] at ht ⊢; exact ht)
    · apply (min_le_left _ _).trans
      rw [hs, min_eq_right h]
      have hq : (1 : ℝ) ≤ ⌊p⌋₊ := by
        exact_mod_cast (show 1 ≤ ⌊p⌋₊ from Nat.le_floor (by simpa using hp))
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (show (2 : ℝ) ≤ B+1 by exact_mod_cast (show 2 ≤ B+1 by omega)) (by positivity))
      linarith [Nat.lt_floor_add_one p]
  have hu : min p (logSize B k s) * logSize B k s ≤ ((s*k*(B+1)^2 : ℕ) : ℝ) := by
    apply (mul_le_mul ha ht (by positivity) (by positivity)).trans_eq
    push_cast
    ring
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu).trans
  rw [Real.rpow_natCast]
  have hw : 2 ^ (s*k*(B+1)^2) ≤ Fintype.card S ^ (8 * (B+1)^2) := by
    rw [pow_mul, pow_mul (Fintype.card S)]
    exact Nat.pow_le_pow_left width _
  exact_mod_cast hw

end
end IntervalSums.CutRelative
