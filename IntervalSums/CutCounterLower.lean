/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import IntervalSums.CutCounters
public import IntervalSums.Flow
public import IntervalSums.ComparisonBits
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width required by counters at a common cut

A slot at each scale encodes an integer. A comparison with the midpoint
of a binary prefix reveals the next bit. Answers from one state may be
wrong, but the state and the set of correct answers on the true search
paths together determine all slot choices. Counting these sets yields
a lower bound on the number of states, independent of how they are built.

This argument concerns decoders of counters at a cut. It does not impose
a width constraint on an arbitrary linear formulation.
-/

namespace IntervalSums.CutCounterLower
open Finset Comparison Flow
noncomputable section

/-- Encode a set of mistakes by its complement. -/
def patterns {I : Type} (U : Finset I) : Finset (Finset I) :=
  U.powerset.filter fun S => 3 * U.card ≤ 4 * S.card

theorem hamming_bound {I : Type} (U : Finset I) :
    (patterns U).card * 3 ^ ((3 * U.card + 3) / 4) ≤ 4 ^ U.card := by
  let d := (3 * U.card + 3) / 4
  calc
    _ = ∑ _S ∈ patterns U, 3 ^ d := by simp [d]
    _ ≤ ∑ S ∈ patterns U, 3 ^ S.card := by
      refine sum_le_sum fun S hS => Nat.pow_le_pow_right (by decide) ?_
      have := (mem_filter.mp hS).2
      unfold d
      omega
    _ ≤ ∑ S ∈ U.powerset, 3 ^ S.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by
      simpa only [prod_const] using! (prod_add_one (f := fun _ => (3 : ℕ)) U).symm

/-- An integral version of exponential growth, with no rounding of logs. -/
theorem exponential_of_count {a p w : ℕ} (h : 2 ^ a ≤ w * p)
    (hp : p * 3 ^ ((3 * a + 3) / 4) ≤ 4 ^ a) :
    2 ^ a ≤ w ^ 8 := by
  let d := (3 * a + 3) / 4
  have hb : 3 ^ d ≤ w * 2 ^ a := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
    calc
      _ ≤ (w * p) * 3 ^ d := Nat.mul_le_mul_right _ h
      _ ≤ w * 4 ^ a := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hp
      _ = 2 ^ a * (w * 2 ^ a) := by
        rw [show 4 = 2 * 2 from rfl, mul_pow]
        ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a * 8))
  calc
    _ = (2 * 2 ^ 8) ^ a := by rw [mul_pow, ← pow_mul, Nat.mul_comm 8 a]
    _ ≤ (3 ^ 6) ^ a := Nat.pow_le_pow_left (by decide) _
    _ ≤ (3 ^ d) ^ 8 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold d; omega)
    _ ≤ (w * 2 ^ a) ^ 8 := Nat.pow_le_pow_left hb _
    _ = _ := by rw [mul_pow, pow_mul]

variable {k s : ℕ} {S : Type}

/-- One slot in each block. -/
abbrev Slots (k s : ℕ) := Fin k → Number s

def midpoint (x : Number s) (i : Fin s) : Number s :=
  ⟨(2 * headBits x i + 1) * 2 ^ (s - (i.val + 1)), by
    have hl := i.isLt
    have hy : headBits x i * 2 ^ (s - i.val) < 2 ^ s :=
      (Nat.div_mul_le_self x.val _).trans_lt x.isLt
    have hdiv : 2 ^ s = 2 ^ i.val * 2 ^ (s - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le hl.le]
    have hlt : headBits x i < 2 ^ i.val := by
      exact Nat.lt_of_mul_lt_mul_right (hy.trans_eq hdiv)
    apply lt_of_lt_of_eq _ hdiv.symm
    rw [show s - i.val = s - (i.val + 1) + 1 by omega, pow_succ', ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)⟩

theorem midpoint_test (x : Number s) (i : Fin s) :
    decide (midpoint x i ≤ x) = bit x i := by
  rw [bit, decide_eq_decide, Fin.le_def, midpoint]
  dsimp only
  rw [← Nat.le_div_iff_mul_le (Nat.two_pow_pos _), head_step x i.isLt]
  change 2 * (headBits x (i.val + 1) / 2) + 1 ≤ headBits x (i.val + 1) ↔ _
  omega

/-- A common set of threshold queries, for all possible slot choices. -/
abbrev Reader (S : Type) (k s : ℕ) := S → Fin k → Number s → Bool

def correct (R : Reader S k s) (x : Slots k s) (q : S) : Finset (Fin s × Fin k) :=
  univ.filter fun ij => R q ij.2 (midpoint (x ij.2) ij.1) = bit (x ij.2) ij.1

theorem recover (R : Reader S k s) {x y : Slots k s} {q : S}
    (h : correct R x q = correct R y q) : x = y := by
  funext j
  have same (t : ℕ) (ht : t ≤ s) : headBits (x j) t = headBits (y j) t := by
    induction t with
    | zero => simp
    | succ i ih =>
      have h₀ := ih (by omega)
      let ii : Fin s := ⟨i,ht⟩
      have hm : midpoint (x j) ii = midpoint (y j) ii := by
        apply Fin.ext
        simp only [midpoint, ii, h₀]
      have he : (ii,j) ∈ correct R x q ↔ (ii,j) ∈ correct R y q := by rw [h]
      simp only [correct, mem_filter, mem_univ, true_and, hm] at he
      have hb : bit (x j) i = bit (y j) i := by
        change R q j (midpoint (y j) ii) = bit (x j) i ↔
          R q j (midpoint (y j) ii) = bit (y j) i at he
        revert he
        cases R q j (midpoint (y j) ii) <;> cases bit (x j) i <;>
          cases bit (y j) i <;> decide
      rw [head_step (x j) ht, head_step (y j) ht] at h₀
      rw [bit, bit, decide_eq_decide] at hb
      omega
  exact Fin.ext (by simpa using same s le_rfl)

theorem width_of_witnesses [Fintype S] (R : Reader S k s)
    (hw : ∀ x : Slots k s, ∃ q, 3 * (s*k) ≤ 4 * (correct R x q).card) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  let U := (univ : Finset (Fin s × Fin k))
  have hc : U.card = s*k := by simp [U]
  choose q hq using hw
  let enc : Slots k s → S × ↥(patterns U) := fun x =>
    (q x, ⟨correct R x (q x), mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), hc.symm ▸ hq x⟩⟩)
  have hi : Function.Injective enc := by
    intro x y he
    have eq := congrArg Prod.fst he
    have hs := congrArg (fun z => z.2.val) he
    change q x = q y at eq
    change correct R x (q x) = correct R y (q y) at hs
    rw [eq] at hs
    exact recover R hs
  have hb := Fintype.card_le_of_injective enc hi
  simp only [Slots, Number, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe, ← pow_mul] at hb
  exact exponential_of_count hb (by rw [← hc]; exact hamming_bound U)


/-- Row error probability under a finite law on the possible states. -/
def error (R : Reader S k s) (x : Slots k s) (L : Law S) (j : Fin k) (t : Number s) : ℝ :=
  L.avg fun q => if R q j t = decide (t ≤ x j) then 0 else 1

theorem error_nonneg (R : Reader S k s) (x : Slots k s) (L : Law S)
    (j : Fin k) (t : Number s) : 0 ≤ error R x L j t := by
  apply L.avg_nonneg
  intro i _
  split <;> simp

/-- At each depth, select the one row queried in each block. -/
theorem witness_of_average (R : Reader S k s) (x : Slots k s) (L : Law S) (hn : L.Normal)
    (he : ∀ i : Fin s, (∑ j, 4 * error R x L j (midpoint (x j) i)) ≤ k) :
    ∃ q, 3 * (s*k) ≤ 4 * (correct R x q).card := by
  have hc : L.avg (fun q => ((correct R x q).card : ℝ)) =
      (s : ℝ) * k - ∑ i : Fin s, ∑ j : Fin k, error R x L j (midpoint (x j) i) := by
    have hc' (q : S) : ((correct R x q).card : ℝ) =
        ∑ i : Fin s, ∑ j : Fin k,
          (1 - if R q j (midpoint (x j) i) = bit (x j) i then (0 : ℝ) else 1) := by
      rw [correct, card_filter, Fintype.sum_prod_type]
      push_cast
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split <;> simp
    simp_rw [hc']
    rw [L.avg_sum]
    simp_rw [L.avg_sum]
    simp only [Law.avg_sub, L.avg_const hn, error, midpoint_test, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hall := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  by_contra! h
  have aux : L.avg (fun q => ((correct R x q).card : ℝ)) ≤
      (3 * ((s : ℝ) * k) - 1) / 4 := by
    conv_rhs => rw [← L.avg_const hn ((3 * ((s : ℝ) * k) - 1) / 4)]
    apply L.avg_mono
    intro i _
    have h₁ : 4 * (correct R x (L.draw i)).card + 1 ≤ 3 * (s*k) := h _
    have h₂ : (4 : ℝ) * (correct R x (L.draw i)).card + 1 ≤ 3 * ((s : ℝ)*k) := by
      exact_mod_cast h₁
    linarith
  linarith

/-- Bernoulli's inequality at one gives the needed mean estimate with integer exponents. -/
theorem testing_mean {p : ℕ} (hp : 0 < p) (hsp : s ≤ p)
    (e : Fin k → Number s → ℝ) (hne : ∀ j a, 0 ≤ e j a)
    (he : ∑ j, ∑ a, (8 * e j a) ^ p ≤ (k : ℝ) * 2 ^ s)
    (t : Fin k → Number s) : (∑ j, 4 * e j (t j)) ≤ k := by
  have hb : (∑ j, (4 * e j (t j)) ^ p) ≤ k := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ p by positivity)
    calc
      _ = ∑ j, (8 * e j (t j)) ^ p := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [← mul_pow]
        ring
      _ ≤ ∑ j, ∑ a, (8 * e j a) ^ p := by
        apply sum_le_sum
        intro j _
        apply single_le_sum (f := fun a => (8 * e j a) ^ p) _ (mem_univ (t j))
        intro a _
        have := hne j a
        positivity
      _ ≤ (k : ℝ) * 2 ^ s := he
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsp) (by positivity)
  have hc := (sum_le_sum (s := univ) (fun j _ =>
    one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 4 * e j (t j) by linarith [hne j (t j)]) p)).trans hb
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
  by_contra! hu
  rw [← mul_sum] at hu
  have hpos := mul_pos (show (0 : ℝ) < p by positivity) (sub_pos.mpr hu)
  linarith

/-- The state distribution may depend on all slot choices. The decoder is fixed.
The moment condition is the normalized Lp bound 1/8, with denominators cleared. -/
theorem width_of_moment [Fintype S] {p : ℕ} (hp : 0 < p) (hsp : s ≤ p)
    (R : Reader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, ∑ j, ∑ a, (8 * error R x (L x) j a) ^ p ≤ (k : ℝ) * 2 ^ s) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  apply width_of_witnesses R
  intro x
  apply witness_of_average R x (L x) (hn x)
  intro i
  exact testing_mean hp hsp _ (error_nonneg R x (L x)) (he x) (fun j => midpoint (x j) i)

/-- The uniform guarantee has no restriction on the number of bits per scale. -/
theorem width_of_uniform [Fintype S]
    (R : Reader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x j a, error R x (L x) j a ≤ 1 / 8) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  apply width_of_witnesses R
  intro x
  apply witness_of_average R x (L x) (hn x)
  intro i
  have h (j : Fin k) : 4 * error R x (L x) j (midpoint (x j) i) ≤ 1 := by
    linarith [he x j (midpoint (x j) i)]
  simpa using sum_le_sum (s := univ) (fun j _ => h j)


section Realization
open CutCounters

/-- Prepend a block of length len with events on the slot (a, a+w]. -/
def prepend (len a w : ℕ) (f : ℕ → Bool) (j : ℕ) : Bool :=
  if j ≤ len then decide (a < j ∧ j ≤ a + w) else f (j - len)

theorem prepend_before {len i : ℕ} (a w : ℕ) (f : ℕ → Bool) (hi : i ≤ len) :
    prefixCount (prepend len a w f) i = min w (i - a) := by
  induction i with
  | zero => simp [prefixCount]
  | succ i ih =>
    rw [prefixCount, ih (by omega), prepend, if_pos hi]
    by_cases h : a < i + 1 ∧ i + 1 ≤ a + w
    · simp only [decide_eq_true h, Bool.toNat_true]
      omega
    · simp only [decide_eq_false h, Bool.toNat_false]
      omega

theorem prepend_after {len a w : ℕ} (f : ℕ → Bool) (ha : a + w ≤ len) (j : ℕ) :
    prefixCount (prepend len a w f) (len + j) = w + prefixCount f j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, prepend_before _ _ _ le_rfl, prefixCount]
    omega
  | succ j ih =>
    rw [← Nat.add_assoc, prefixCount, ih, prefixCount, prepend, if_neg (by omega),
      show len + j + 1 - len = j + 1 by omega, Nat.add_assoc]

/-- Every block has 2^s slots. The lengths of consecutive slots in a block are equal.
The largest block comes first. -/
def stream : (k : ℕ) → Slots k s → ℕ → Bool
  | 0, _ => fun _ => false
  | k+1, x =>
    prepend (2^s * 2^k) ((x (Fin.last k)).val * 2^k) (2^k)
      (stream k fun j => x j.castSucc)

/-- The last physical cut is common to all rows. -/
def lastCut (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2^s * 2^k + lastCut s k

theorem lastCut_eq (s k : ℕ) : lastCut s k = 2^s * (2^k - 1) := by
  induction k with
  | zero => simp [lastCut]
  | succ k ih =>
    rw [lastCut, ih, ← Nat.mul_add, pow_succ]
    have := Nat.two_pow_pos k
    congr 1
    omega

/-- The starting cut precedes the first position of a slot. -/
def start (s : ℕ) : (k : ℕ) → Fin k → Number s → ℕ
  | 0, j, _ => Fin.elim0 j
  | k+1, j, t => Fin.lastCases (motive := fun _ => ℕ)
    (t.val * 2^k) (fun r => 2^s * 2^k + start s k r t) j

theorem start_lt (j : Fin k) (t : Number s) : start s k j t < lastCut s k := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r => ?_) j
    · simp only [start, Fin.lastCases_last, lastCut]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t.isLt (Nat.two_pow_pos k))
        (Nat.le_add_right ..)
    · simp only [start, Fin.lastCases_castSucc, lastCut]
      exact Nat.add_lt_add_left (ih r) _

theorem slot_end_le (t : Number s) (k : ℕ) :
    t.val * 2^k + 2^k ≤ 2^s * 2^k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ t.isLt

theorem total_events (x : Slots k s) :
    prefixCount (stream k x) (lastCut s k) = 2^k - 1 := by
  induction k with
  | zero => simp [lastCut, prefixCount]
  | succ k ih =>
    rw [lastCut, stream, prepend_after _ (slot_end_le _ _), ih, pow_succ]
    have := Nat.two_pow_pos k
    omega

/-- The suffix beginning at slot t contains one hit at stride 2^j precisely when
the chosen slot in block j is t or later. -/
theorem threshold_difference (x : Slots k s) (j : Fin k) (t : Number s) :
    prefixCount (stream k x) (lastCut s k) / 2^j.val -
      prefixCount (stream k x) (start s k j t) / 2^j.val =
        if t ≤ x j then 1 else 0 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [total_events, stream, start, Fin.lastCases_last,
        prepend_before _ _ _ (Nat.mul_le_mul_right _ t.isLt.le), Fin.val_last]
      have h : (2^(k+1)-1)/2^k = 1 := by
        have := Nat.two_pow_pos k
        rw [pow_succ]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h]
      split
      next hle =>
        have := Nat.mul_le_mul_right (2^k) (Fin.le_def.mp hle)
        rw [Nat.sub_eq_zero_of_le this]
        simp
      next hgt =>
        have hle : (x (Fin.last k)).val + 1 ≤ t.val := lt_of_not_ge hgt
        have hm := Nat.mul_le_mul_right (2^k) hle
        rw [Nat.succ_mul] at hm
        rw [min_eq_left (by omega), Nat.div_self (Nat.two_pow_pos _)]
    · rw [lastCut, stream, start, Fin.lastCases_castSucc,
        prepend_after _ (slot_end_le _ _), prepend_after _ (slot_end_le _ _), Fin.val_castSucc]
      have shift (n : ℕ) : (2^k + n) / 2^r.val = n / 2^r.val + 2^(k-r.val) := by
        rw [Nat.add_comm, show 2^k = 2^(k-r.val) * 2^r.val by
          rw [← pow_add, Nat.sub_add_cancel r.isLt.le],
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      rw [shift, shift, Nat.add_sub_add_right]
      exact ih (fun i => x i.castSucc) r

def atCut (x : Slots k s) (j : Fin k) (t : Number s) : ℕ :=
  count 1 (prefixCount (hits (2^j.val) (stream k x))) (start s k j t) (lastCut s k)

theorem atCut_eq (x : Slots k s) (j : Fin k) (t : Number s) :
    atCut x j t = if t ≤ x j then 1 else 0 := by
  rw [atCut, count_hits, threshold_difference]
  split <;> decide


/-- Any proposed forward value differing at the last cut requires an
incorrect local test somewhere on the row. -/
theorem wrong_implies_failure (x : Slots k s) (j : Fin k) (t : Number s) (A : ℕ → ℕ)
    (h : A (lastCut s k) ≠ atCut x j t) :
    0 < failures 1 (forward (start s k j t) (prefixCount (hits (2^j.val) (stream k x))))
      (forward (start s k j t) A) (lastCut s k - start s k j t) := by
  let a := start s k j t
  let b := lastCut s k
  have hab : a ≤ b := (start_lt j t).le
  have hsub : a + (b-a) = b := Nat.add_sub_of_le hab
  by_contra! hz
  have hex := (failures_zero_iff_count 1
    (forward_mono a (prefixCount_mono (hits (2^j.val) (stream k x))))
    (forward a A) (b-a)).mp (Nat.eq_zero_of_le_zero hz) (b-a) le_rfl
  simp only [forward, count, hsub, Nat.add_zero] at hex
  exact h hex

abbrev CounterReader (S : Type) (k s : ℕ) := S → Fin k → Number s → ℕ

def counterError (R : CounterReader S k s) (x : Slots k s) (L : Law S)
    (j : Fin k) (t : Number s) : ℝ :=
  L.avg fun q => if R q j t = atCut x j t then 0 else 1

def nonzero (R : CounterReader S k s) : Reader S k s :=
  fun q j t => decide (R q j t ≠ 0)

theorem error_le_counterError (R : CounterReader S k s) (x : Slots k s) (L : Law S)
    (j : Fin k) (t : Number s) :
    error (nonzero R) x L j t ≤ counterError R x L j t := by
  apply L.avg_mono
  intro i _
  by_cases he : R (L.draw i) j t = atCut x j t
  · rw [if_pos he, nonzero, he, atCut_eq]
    split <;> simp_all
  · rw [if_neg he]
    split <;> simp

/-- On the explicit family of event streams, every state decoder satisfying
the normalized pth moment bound has exponentially many states in s*k.
Taking s = min k p gives the finite exponent regime. -/
theorem counter_width_moment [Fintype S] {p : ℕ} (hp : 0 < p) (hsp : s ≤ p)
    (R : CounterReader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, ∑ j, ∑ a, (8 * counterError R x (L x) j a) ^ p ≤ (k : ℝ) * 2 ^ s) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  apply width_of_moment hp hsp (nonzero R) L hn
  intro x
  apply le_trans _ (he x)
  refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (error_nonneg _ _ _ _ _))
    (mul_le_mul_of_nonneg_left (error_le_counterError R x _ j a) (by norm_num)) p

/-- For uniform accuracy one may take s = k, giving a quadratic exponent
while the length of the stream is below 2^(2*k). -/
theorem counter_width_uniform [Fintype S]
    (R : CounterReader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x j a, counterError R x (L x) j a ≤ 1 / 8) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 :=
  width_of_uniform (nonzero R) L hn fun x j a =>
    (error_le_counterError R x _ j a).trans (he x j a)

theorem lastCut_lt (hs : s ≤ k) : lastCut s k < 2 ^ (2*k) := by
  rw [lastCut_eq, two_mul, pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))
    (Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos k; omega) (Nat.two_pow_pos _))


/-- Size parameter counting one plus the number of columns and rows. -/
def logSize (k s : ℕ) := Nat.log 2 (1 + lastCut s k + k * 2^s)

theorem logSize_bounds (hs : s ≤ k) : k ≤ logSize k s ∧ logSize k s ≤ 2*k := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    rw [lastCut_eq]
    have h := Nat.le_mul_of_pos_left (2^k - 1) (Nat.two_pow_pos s)
    omega
  · have hrow : k * 2^s < 2^(2*k) := by
      rw [two_mul, pow_add]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos s))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
    have h : 1 + lastCut s k + k * 2^s < 2^(2*k+1) := by
      rw [pow_succ]
      have := lastCut_lt hs
      omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) h)

private theorem rescale {a b w : ℕ} (h : 2 ^ (s*k) ≤ w ^ 8)
    (ha : a ≤ 2*s) (hb : b ≤ 2*k) : 2^(a*b) ≤ w^32 := by
  calc
    _ ≤ 2^((2*s)*(2*k)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ha hb)
    _ = (2^(s*k))^4 := by rw [← pow_mul, show 2*s*(2*k) = s*k*4 by ring]
    _ ≤ (w^8)^4 := Nat.pow_le_pow_left h _
    _ = _ := by rw [← pow_mul]

theorem counter_width_moment_log [Fintype S] {p : ℕ} (hp : 0 < p) (hs : s = min k p)
    (R : CounterReader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, ∑ j, ∑ a, (8 * counterError R x (L x) j a) ^ p ≤ (k : ℝ) * 2 ^ s) :
    2 ^ (min p (logSize k s) * logSize k s) ≤ Fintype.card S ^ 32 := by
  have hb := (logSize_bounds (show s ≤ k by omega)).2
  exact rescale (counter_width_moment hp (by omega) R L hn he) (by omega) hb

theorem counter_width_uniform_log [Fintype S]
    (R : CounterReader S k k) (L : Slots k k → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x j a, counterError R x (L x) j a ≤ 1 / 8) :
    2 ^ (logSize k k ^ 2) ≤ Fintype.card S ^ 32 := by
  have hb := (logSize_bounds (le_refl k)).2
  rw [sq]
  exact rescale (counter_width_uniform R L hn he) hb hb


/-- For nonnegative row errors with normalized real pth moment at most
(1/8)^p, the normalized qth moment of eight times the errors is at most
one, for every positive integer q ≤ p. Use the tangent bound for the
power p/q at one. -/
theorem integer_moment_of_real {p : ℝ} {q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hqp : (q : ℝ) ≤ p) (e : Fin k → Number s → ℝ)
    (hne : ∀ j a, 0 ≤ e j a)
    (he : (∑ j, ∑ a, e j a ^ p) / ((k : ℝ) * 2 ^ s) ≤ (1 / 8 : ℝ) ^ p) :
    (∑ j, ∑ a, (8 * e j a) ^ q) ≤ (k : ℝ) * 2 ^ s := by
  have hr : 1 ≤ p / (q : ℝ) := (one_le_div (by positivity)).mpr hqp
  have hsum : (∑ j, ∑ a, (8 * e j a) ^ p) ≤ (k : ℝ) * 2 ^ s := by
    have hu := (div_le_iff₀ (by positivity)).mp he
    simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (hne _ _), ← mul_sum]
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (8 : ℝ) ^ p)).trans_eq
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have ht (j : Fin k) (a : Number s) :
      1 + p / q * ((8 * e j a) ^ q - 1) ≤ (8 * e j a) ^ p := by
    have h : 0 ≤ 8 * e j a := mul_nonneg (by norm_num) (hne _ _)
    have h' : -1 ≤ (8 * e j a) ^ q - 1 := by linarith [pow_nonneg h q]
    apply (one_add_mul_self_le_rpow_one_add h' hr).trans_eq
    rw [add_sub_cancel, ← Real.rpow_natCast_mul h, mul_div_cancel₀ _ (by positivity)]
  have hb := (sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun a _ => ht j a))).trans hsum
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Number, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hb
  by_contra! h
  have hpos := mul_pos (zero_lt_one.trans_le hr) (sub_pos.mpr h)
  linarith

/-- Finite real exponent. Any common state decoder with this error
guarantee on all our concrete streams must have at least 2^(s*k/8)
states. The number of rows k*2^s is positive by hypothesis. -/
theorem counter_width_real [Fintype S] {p : ℝ} (hk : 0 < k) (hp : 1 ≤ p)
    (hs : s ≤ ⌊p⌋₊)
    (R : CounterReader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, (∑ j, ∑ a, counterError R x (L x) j a ^ p) / ((k : ℝ) * 2 ^ s)
      ≤ (1 / 8 : ℝ) ^ p) :
    2 ^ (s*k) ≤ Fintype.card S ^ 8 := by
  have hq : 0 < ⌊p⌋₊ := Nat.le_floor (by simpa using hp)
  apply counter_width_moment hq hs R L hn
  intro x
  apply integer_moment_of_real hk hq (Nat.floor_le (zero_le_one.trans hp)) _ _ (he x)
  intro j a
  exact (error_nonneg (nonzero R) x (L x) j a).trans (error_le_counterError R x _ j a)

/-- The exponent in terms of the binary logarithm of the number of
columns plus the number of rows plus one. The bound includes p = 1. -/
theorem counter_width_real_log [Fintype S] {p : ℝ} (hk : 0 < k) (hp : 1 ≤ p)
    (hs : s = min k ⌊p⌋₊)
    (R : CounterReader S k s) (L : Slots k s → Law S) (hn : ∀ x, (L x).Normal)
    (he : ∀ x, (∑ j, ∑ a, counterError R x (L x) j a ^ p) / ((k : ℝ) * 2 ^ s)
      ≤ (1 / 8 : ℝ) ^ p) :
    (2 : ℝ) ^ (min p (logSize k s) * logSize k s) ≤ (Fintype.card S : ℝ) ^ 32 := by
  have width := counter_width_real hk hp (show s ≤ ⌊p⌋₊ by omega) R L hn he
  have hb : (logSize k s : ℝ) ≤ 2 * k := by
    exact_mod_cast (logSize_bounds (show s ≤ k by omega)).2
  have ha : min p (logSize k s) ≤ 2 * (s : ℝ) := by
    rcases le_total k ⌊p⌋₊ with h|h
    · have hsk : s = k := hs.trans (min_eq_left h)
      exact (min_le_right _ _).trans (by rw [hsk] at hb ⊢; exact hb)
    · apply (min_le_left _ _).trans
      rw [hs, min_eq_right h]
      have hq : (1 : ℝ) ≤ ⌊p⌋₊ := by
        exact_mod_cast (show 1 ≤ ⌊p⌋₊ from Nat.le_floor (by simpa using hp))
      linarith [Nat.lt_floor_add_one p]
  have hb' : min p (logSize k s) * logSize k s ≤ ((s*k*4 : ℕ) : ℝ) := by
    apply (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq
    push_cast
    ring
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb').trans
  rw [Real.rpow_natCast]
  have hw : 2 ^ (s*k*4) ≤ Fintype.card S ^ 32 := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left width 4 |>.trans_eq (pow_mul _ 8 4).symm
  exact_mod_cast hw

end Realization
end
end IntervalSums.CutCounterLower
