/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCode
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Inclusive pivot searches and their cost

The binary search always stays in its permitted range. Its two successor
pivots inherit inclusive ranges whose total excess length is unchanged.
A discrete estimate for the sum of binary logarithms avoids rounding
real logarithms separately at every search.
-/

namespace IntervalSums.Anchor.Search
open Finset

def findBin (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | k+1, l, h =>
    if l < h then
      let m := (l+h)/2
      if test m then findBin test k l m else findBin test k (m+1) h
    else l

theorem in_range (test : ℕ → Bool) (k : ℕ) {l h : ℕ} (hl : l ≤ h) :
    l ≤ findBin test k l h ∧ findBin test k l h ≤ h := by
  induction k generalizing l h with
  | zero => exact ⟨le_rfl, hl⟩
  | succ k ih =>
    simp only [findBin]
    split_ifs
    · have := ih (l := l) (h := (l+h)/2) (by omega)
      omega
    · have := ih (l := (l+h)/2 + 1) (h := h) (by omega)
      omega
    · omega

theorem truthful (test : ℕ → Bool) {l h x k : ℕ}
    (ht : ∀ i, l ≤ i → i < h → (test i = true ↔ x ≤ i))
    (hx : l ≤ x ∧ x ≤ h) (hk : h - l + 1 ≤ 2^k) : findBin test k l h = x := by
  induction k generalizing l h with
  | zero => rw [findBin]; simp only [pow_zero] at hk; omega
  | succ k ih =>
    rw [findBin]
    rw [pow_succ] at hk
    by_cases hlt : l < h
    · rw [if_pos hlt]
      have he := ht ((l+h)/2) (by omega) (by omega)
      dsimp only
      split
      · rename_i h
        have := he.mp h
        exact ih (fun i hi hi' => ht i hi (by omega)) (by omega) (by omega)
      · rename_i h
        have := mt he.mpr h
        exact ih (fun i hi hi' => ht i (by omega) hi') (by omega) (by omega)
    · rw [if_neg hlt]; omega

theorem inclusive (test : ℕ → Bool) (k : ℕ) {l h : ℕ} (hl : l ≤ h) :
    let p := findBin test k l h
    (p-l) + (h-p) = h-l := by
  have := in_range test k hl
  dsimp only
  omega

/-- Above a cutoff of b bits, the extra cost can be charged linearly
to the excess range, divided by 2^b. -/
theorem logarithm (e b : ℕ) :
    2^b * Nat.clog 2 (e+1) ≤ 2^b * b + e := by
  let k := Nat.clog 2 (e+1)
  rcases le_or_gt k b with h | h
  · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
  have he : 1 < e+1 := by
    by_contra! h'
    have hz : k ≤ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h'
    omega
  let r := k - b - 1
  have hp : 2^b * (r+1) ≤ e := by
    calc
      _ ≤ 2^b * 2^r := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2^k.pred := by rw [← pow_add, Nat.pred_eq_sub_one]; congr 1; unfold r; omega
      _ ≤ e := Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self 2 he)
  change 2^b * k ≤ _
  rw [show k = b + (r+1) by unfold r; omega, Nat.mul_add]
  exact Nat.add_le_add_left hp _

structure Level (q v : ℕ) where
  active : ℕ
  capacity : active ≤ v
  excess : Fin active → ℕ
  total : ∑ i, excess i ≤ q

def Level.cost {q v : ℕ} (x : Level q v) := ∑ i, Nat.clog 2 (x.excess i + 1)

theorem Level.bound {q v b : ℕ} (x : Level q v) (hb : q ≤ v * 2^b) :
    x.cost ≤ v * (b+1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
  rw [cost, mul_sum]
  refine le_trans (sum_le_sum fun i _ => logarithm (x.excess i) b) ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  simp
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ x.capacity) (x.total.trans hb)).trans_eq (by ring)

private theorem beginning (r b : ℕ) :
    (∑ i ∈ range r, 2^i * (r-i+b+1)) ≤ 2^r * (b+3) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    have he : (∑ i ∈ range (r+1-1), 2^i * (r+1-i+b+1)) =
        ∑ i ∈ range r, 2^i * (r-i+(b+1)+1) := by
      rw [Nat.add_sub_cancel]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      congr 1
      omega
    rw [Nat.add_sub_cancel] at he
    rw [he, pow_succ, Nat.add_sub_cancel_left]
    exact (Nat.add_le_add_right (ih (b+1)) _).trans_eq (by ring)

theorem comparison_count {m s b : ℕ} (hs : 0 < s) (hb : 2^m ≤ s * 2^b)
    (x : ∀ i : ℕ, Level (2^m) (min (2^i) s)) :
    ∑ i ∈ range m, (x i).cost ≤ s * (b+2)^2 := by
  let r := m-b
  have hr : 2^r ≤ s := by
    by_cases hm : b ≤ m
    · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
      unfold r
      rwa [← pow_add, Nat.sub_add_cancel hm]
    · unfold r; rwa [Nat.sub_eq_zero_of_le (by omega : m ≤ b), pow_zero]
  have h₁ : ∑ i ∈ range r, (x i).cost ≤ s * (b+3) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hr)
    refine le_trans (sum_le_sum ?_) (beginning r b)
    intro i hi
    have hi' := mem_range.mp hi
    have hle : 2^i ≤ s := (Nat.pow_le_pow_right (by decide) hi'.le).trans hr
    refine ((x i).bound (b := r-i+b) ?_).trans_eq (by rw [min_eq_left hle])
    rw [min_eq_left hle, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have h₂ : ∑ i ∈ range (m-r), (x (r+i)).cost ≤ b * (s * (b+1)) := by
    refine le_trans (sum_le_sum (g := fun _ => s * (b+1)) ?_) ?_
    · intro i _
      apply le_trans ((x (r+i)).bound (b := b) ?_)
      · exact Nat.mul_le_mul_right _ (min_le_right _ _)
      · rcases le_total (2^(r+i)) s with hx | hx
        · rw [min_eq_left hx, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
        · rwa [min_eq_right hx]
    · simp
      exact Nat.mul_le_mul_right _ (by unfold r; omega)
  rw [← show range (r+(m-r)) = range m by congr 1; unfold r; omega, sum_range_add]
  exact (Nat.add_le_add h₁ h₂).trans (by nlinarith)

theorem ratio_index {m s : ℕ} (hs : 0 < s) (hq : s ≤ 2^m) :
    let b := m - Nat.log 2 s
    2^m ≤ s * 2^b ∧ s * 2^b ≤ 2 * 2^m := by
  intro b
  have hl := Nat.log_mono_right (b := 2) hq
  rw [Nat.log_pow (by decide)] at hl
  have he : Nat.log 2 s + b = m := Nat.add_sub_of_le hl
  constructor
  · have hh := Nat.mul_le_mul_right (2^b) (Nat.pow_log_le_self 2 hs.ne')
    rwa [← pow_add, he] at hh
  · have hh := Nat.mul_le_mul_right (2^b)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
    rw [pow_succ, Nat.mul_right_comm, ← pow_add, he, Nat.mul_comm (2^m)] at hh
    exact hh

private theorem growth (b : ℕ) : (b+2)^3 ≤ 128 * 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    match b with
    | 0 | 1 => decide
    | b+2 =>
      rw [pow_succ 2 (b+2)]
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]

/-- The cubic form avoids fractional exponents. This is equivalent to
a constant times q·(s/q)^(1/3)·(d+1), with d covering log D. The parameter
c is the number of bits per comparison divided by d+1. The v retained
indices include all ancestors. -/
theorem budget {m s v b : ℕ} (d c : ℕ) (hb : s * 2^b ≤ 2 * 2^m)
    (hv : v ≤ s * (b+2)) (walks : ℕ) (hw : walks ≤ s * (b+2)^2) :
    (Description.bits m v b d + walks * (c * (d+1))) ^ 3 ≤
      (64 * (38+c) * (d+1)) ^ 3 * s * (2^m)^2 := by
  let q := 2^m
  let r := s * (b+2)^2
  let a := Nat.sqrt (q*v)
  have he : s * (b+2)^3 ≤ 256*q := by
    refine (Nat.mul_le_mul_left _ (growth b)).trans ?_
    have hh := Nat.mul_le_mul_left 128 hb
    unfold q
    linarith
  have hr : r ^ 3 ≤ 64^3 * s * q^2 := by
    calc
      _ = s * (s * (b+2)^3)^2 := by unfold r; ring
      _ ≤ s * (256*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)
      _ ≤ _ := by nlinarith [Nat.zero_le (s*q^2)]
  have ha : a ^ 3 ≤ 64^3 * s * q^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (a*a)^3 := by ring
      _ ≤ (q*v)^3 := Nat.pow_le_pow_left (Nat.sqrt_le _) _
      _ ≤ (q * (s * (b+2))) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) _
      _ = q^3 * s^2 * (s*(b+2)^3) := by ring
      _ ≤ q^3 * s^2 * (256*q) := Nat.mul_le_mul_left _ he
      _ ≤ _ := by nlinarith [Nat.zero_le (q^4*s^2)]
  have hc : v * (4*b+8*d+14) ≤ r * (14*(d+1)) := by
    apply (Nat.mul_le_mul_right _ hv).trans
    unfold r
    exact (Nat.mul_le_mul_left _ (show 4*b+8*d+14 ≤ (b+2)*(14*(d+1)) by
      nlinarith [Nat.zero_le (b*d)])).trans_eq (by ring)
  let w := max r a
  have hw' : w^3 ≤ 64^3 * s * q^2 := by
    unfold w
    rcases le_total r a with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hrw : r ≤ w := le_max_left _ _
  have haw : a ≤ w := le_max_right _ _
  have hx : Description.bits m v b d + walks * (c*(d+1)) ≤ w * ((38+c)*(d+1)) := by
    unfold Description.bits
    apply (Nat.add_le_add (Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ hrw))
      (Nat.mul_le_mul_left 24 haw)) (Nat.mul_le_mul_right _ (hw.trans hrw))).trans
    nlinarith [Nat.zero_le (w*d)]
  refine (Nat.pow_le_pow_left hx 3).trans ?_
  rw [mul_pow w]
  exact (Nat.mul_le_mul_right _ hw').trans_eq (by unfold q; ring)

end IntervalSums.Anchor.Search
