/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift inequalities and the expected penalty

We index turns starting at one. For a right neighbor, the first usable
turn is the first zero bit of the block index, read from low to high.
For a left neighbor it is the first one bit. This concerns geometric
neighbors, independently of whether either neighbor is occupied.

The counting argument is finite. Under a shift modulo `2^H`, prescribing
`i` consecutive bits leaves the high `H-(h+i)` bits and the low `h` bits
free. The final estimate sums a finite geometric series and works for any
truncation distance, including one larger than the height of the tree.
-/

namespace IntervalSums.Shift

/-- The mask for the first `i` turns to pass without finding a neighbor. -/
def mask (right : Bool) (i : Nat) : Nat := if right then 2 ^ i - 1 else 0

/-- A directional record, including the tail. The root has height `H+1`.
At the cap `K` we do not inspect the last turn. -/
def Records (H h K r : Nat) (right : Bool) (k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ K ∧ h + k ≤ H + 1 ∧
  r / 2 ^ h % 2 ^ (k - 1) = mask right (k - 1) ∧
  (k = K ∨ r / 2 ^ h % 2 ^ k ≠ mask right k)

instance (H h K r : Nat) (right : Bool) (k : Nat) :
    Decidable (Records H h K r right k) := by
  unfold Records
  infer_instance

private theorem mask_mod (right : Bool) {i j : Nat} (h : i ≤ j) :
    mask right j % 2 ^ i = mask right i := by
  cases right with
  | false => simp [mask]
  | true =>
    simp only [mask, ↓reduceIte]
    have hi : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hj : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have ha := Nat.mod_lt (2 ^ j - 1) hi
    have hb : ((2 ^ j - 1) % 2 ^ i + 1) % 2 ^ i = 0 := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hj,
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)]
    by_cases hc : (2 ^ j - 1) % 2 ^ i + 1 < 2 ^ i
    · rw [Nat.mod_eq_of_lt hc] at hb
      omega
    · omega

private theorem Records.le {H h K r i j : Nat} {right : Bool}
    (hi : Records H h K r right i) (hj : Records H h K r right j) : i ≤ j := by
  rcases hi with ⟨_, hiK, _, hpre, _⟩
  rcases hj with ⟨_, _, _, _, hjK | hstop⟩
  · omega
  by_cases h : j ≤ i - 1
  · exfalso
    apply hstop
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), hpre, mask_mod right h]
  · omega

/-- Even at the cap there is at most one record in each direction. -/
theorem Records.unique {H h K r i j : Nat} {right : Bool}
    (hi : Records H h K r right i) (hj : Records H h K r right j) : i = j :=
  Nat.le_antisymm (hi.le hj) (hj.le hi)

/-- The height-`h` blocks with indices `a,j,b` belong to one common
ancestor `d` levels up. Repeat the middle index for an unused anchor. -/
def Joined (a j b d : ℕ) : Prop :=
  a / 2 ^ d = j / 2 ^ d ∧ j / 2 ^ d = b / 2 ^ d

instance (a j b d : ℕ) : Decidable (Joined a j b d) := by
  unfold Joined
  infer_instance

theorem Joined.mono {a j b d t : ℕ} (hj : Joined a j b d) (hd : d ≤ t) :
    Joined a j b t := by
  obtain ⟨h₁, h₂⟩ := hj
  have hd' : 2 ^ t = (2 : ℕ) ^ d * 2 ^ (t - d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hd]
  unfold Joined
  simp only [hd', ← Nat.div_div_eq_div_mul, h₁, h₂, and_self]

/-- Search from the root towards the blocks, stopping at the lowest
ancestor containing all three blocks. -/
def meeting (a j b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if Joined a j b d then meeting a j b d else d + 1

theorem meeting_spec {a j b t : ℕ} (hroot : Joined a j b t) :
    meeting a j b t ≤ t ∧ Joined a j b (meeting a j b t) ∧
    ∀ d, d < meeting a j b t → ¬ Joined a j b d := by
  induction t with
  | zero => exact ⟨le_rfl, hroot, fun d hd => (Nat.not_lt_zero d hd).elim⟩
  | succ t ih =>
    rw [meeting]
    split
    · rename_i h
      exact ⟨Nat.le_succ_of_le (ih h).1, (ih h).2⟩
    · rename_i h
      exact ⟨le_rfl, hroot, fun d hd hj => h (hj.mono (Nat.le_of_lt_succ hd))⟩

/-- Two consecutive blocks belong to distinct ancestors at depth `d`
exactly when the left block is last and the right block is first. -/
private theorem boundary {a b : ℕ} (hab : b = a + 1) (d : ℕ) :
    (a / 2 ^ d ≠ b / 2 ^ d ↔ a % 2 ^ d = mask true d) ∧
    (a / 2 ^ d ≠ b / 2 ^ d ↔ b % 2 ^ d = mask false d) := by
  subst b
  simp only [mask, ↓reduceIte, Bool.false_eq_true]
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hlo := Nat.mod_lt a hp
  have ha := Nat.div_add_mod' a (2 ^ d)
  by_cases hn : a % 2 ^ d + 1 < 2 ^ d
  · have hb : (a + 1) / 2 ^ d = a / 2 ^ d := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.succ_mul]
        omega
    rw [hb, ← Nat.mod_add_mod a, Nat.mod_eq_of_lt hn]
    omega
  · have e : a % 2 ^ d + 1 = 2 ^ d := by omega
    have hc : (a + 1) % 2 ^ d = 0 := by rw [← Nat.mod_add_mod a, e, Nat.mod_self]
    have hb : a / 2 ^ d ≠ (a + 1) / 2 ^ d := by
      intro he
      have ht := Nat.div_add_mod' (a + 1) (2 ^ d)
      rw [← he, hc] at ht
      omega
    omega

/-- The higher of the two anchor meetings is always paid for by a
directional record of the central cut. This also covers a dropped
correction, for which the cost is charged at the cap `K`. -/
theorem meeting_record {H h K x r y : ℕ} (hh : h ≤ H + 1) (hy : y < 2 ^ (H + 1))
    (hxr : x ≤ r) (hry : r ≤ y) (hl : r / 2 ^ h ≤ x / 2 ^ h + 1)
    (hr : y / 2 ^ h ≤ r / 2 ^ h + 1) :
    let k := min (meeting (x / 2 ^ h) (r / 2 ^ h) (y / 2 ^ h) (H + 1 - h)) K
    k = 0 ∨ ∃ right, Records H h K r right k := by
  let a := x / 2 ^ h
  let j := r / 2 ^ h
  let b := y / 2 ^ h
  let m := meeting a j b (H + 1 - h)
  let k := min m K
  change k = 0 ∨ ∃ right, Records H h K r right k
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  have root (z : ℕ) (hz : z ≤ y) : z / 2 ^ h / 2 ^ (H + 1 - h) = 0 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hh]
    exact Nat.div_eq_of_lt (hz.trans_lt hy)
  have joined : Joined a j b (H + 1 - h) := by
    unfold Joined a j b
    rw [root x (hxr.trans hry), root r hry, root y le_rfl]
    exact ⟨rfl,rfl⟩
  have bound : m ≤ H + 1 - h := (meeting_spec joined).1
  have endAt : Joined a j b m := (meeting_spec joined).2.1
  have sep : ¬Joined a j b (k - 1) := (meeting_spec joined).2.2 _ (show k - 1 < m by omega)
  have lower : a ≤ j := Nat.div_le_div_right hxr
  have upper : j ≤ b := Nat.div_le_div_right hry
  change j ≤ a + 1 at hl
  change b ≤ j + 1 at hr
  by_cases e : a / 2 ^ (k - 1) = j / 2 ^ (k - 1)
  · have ne : j / 2 ^ (k - 1) ≠ b / 2 ^ (k - 1) := fun he => sep ⟨e, he⟩
    have adj : b = j + 1 := by
      have : j ≠ b := fun he => ne (by rw [he])
      omega
    refine ⟨true, by omega, by omega, by omega, (boundary adj _).1.mp ne, ?_⟩
    by_cases cap : k = K
    · exact Or.inl cap
    exact Or.inr fun e' => (boundary adj k).1.mpr e' (by rw [show k = m by omega]; exact endAt.2)
  · have adj : j = a + 1 := by
      have : a ≠ j := fun he => e (by rw [he])
      omega
    refine ⟨false, by omega, by omega, by omega, (boundary adj _).2.mp e, ?_⟩
    by_cases cap : k = K
    · exact Or.inl cap
    exact Or.inr fun e' => (boundary adj k).2.mpr e' (by rw [show k = m by omega]; exact endAt.1)

private theorem cancel_shift (R m : Nat) {a b : Nat} (ha : a < m) (hb : b < m)
    (e : (R + a) % m = (R + b) % m) : a = b := by
  have hm : 0 < m := by omega
  have undo (x : Nat) (hx : x < m) : (m - R % m + (R + x)) % m = x := by
    rw [← Nat.add_mod_mod, ← Nat.mod_add_mod R, Nat.add_mod_mod,
      ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt R hm)),
      Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  have h := Nat.add_mod_eq_add_mod_left (m - R % m) e
  rwa [undo a ha, undo b hb] at h

private theorem slice_mod (x H h i : Nat) (fit : h + i ≤ H) :
    x % 2 ^ H / 2 ^ h % 2 ^ i = x / 2 ^ h % 2 ^ i := by
  have dvd : 2 ^ h * 2 ^ i ∣ (2 ^ H : Nat) := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ fit
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self]

/-- Recover the rank from its high bits, a prescribed string and its low bits. -/
private theorem unpack {x y h i : Nat}
    (high : x / 2 ^ (h + i) = y / 2 ^ (h + i))
    (mid : x / 2 ^ h % 2 ^ i = y / 2 ^ h % 2 ^ i)
    (low : x % 2 ^ h = y % 2 ^ h) : x = y := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at high
  have blocks : x / 2 ^ h = y / 2 ^ h := by
    calc
      _ = 2 ^ i * (x / 2 ^ h / 2 ^ i) + x / 2 ^ h % 2 ^ i := (Nat.div_add_mod _ _).symm
      _ = y / 2 ^ h := by rw [high, mid, Nat.div_add_mod]
  calc
    _ = 2 ^ h * (x / 2 ^ h) + x % 2 ^ h := (Nat.div_add_mod _ _).symm
    _ = y := by rw [blocks, low, Nat.div_add_mod]

open Finset

/-- At most one shift in `2^i` has the prescribed string of `i` bits
starting at bit `h`. The unshifted rank `R` is unrestricted. -/
theorem slice_count (H h i R b : ℕ) (fit : h + i ≤ H) :
    ((range (2 ^ H)).filter (fun c => (R + c) / 2 ^ h % 2 ^ i = b)).card * 2 ^ i ≤ 2 ^ H := by
  let f (c : ℕ) := ((R + c) % 2 ^ H / 2 ^ (h + i), (R + c) % 2 ^ H % 2 ^ h)
  have size : 2 ^ (H - (h + i)) * 2 ^ (h + i) = (2 ^ H : ℕ) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel fit]
  have bound : ((range (2 ^ H)).filter (fun c => (R + c) / 2 ^ h % 2 ^ i = b)).card ≤
      (range (2 ^ (H - (h + i))) ×ˢ range (2 ^ h)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro c _
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
      change (R + c) % 2 ^ H / 2 ^ (h + i) < 2 ^ (H - (h + i))
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), size]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · intro a ha c hc e
      simp only [mem_coe] at ha hc
      obtain ⟨ha', ea⟩ := mem_filter.mp ha
      obtain ⟨hc', ec⟩ := mem_filter.mp hc
      apply cancel_shift R (2 ^ H) (mem_range.mp ha') (mem_range.mp hc')
      apply unpack (h := h) (i := i) (congrArg Prod.fst e) _ (congrArg Prod.snd e)
      rw [slice_mod _ _ _ _ fit, slice_mod _ _ _ _ fit, ea, ec]
  rw [card_product, card_range, card_range] at bound
  apply (Nat.mul_le_mul_right (2 ^ i) bound).trans
  rw [Nat.mul_assoc, ← Nat.pow_add 2 h i, size]

/-- The shift inequality for distance `i+1` in either direction. When
`h+i > H`, this distance cannot be recorded, even at the tail. -/
theorem record_count (H h K R i : ℕ) (right : Bool) :
    ((range (2 ^ H)).filter (fun c => Records H h K (R + c) right (i + 1))).card *
      2 ^ i ≤ 2 ^ H := by
  by_cases fit : h + i ≤ H
  · apply le_trans _ (slice_count H h i R (mask right i) fit)
    apply Nat.mul_le_mul_right _ (card_le_card ?_)
    intro c hc
    obtain ⟨hc', _, _, _, hd, _⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc', hd⟩
  · have empty : ∀ c, ¬Records H h K (R + c) right (i + 1) := by
      rintro c ⟨_, _, hfit, _⟩
      omega
    simp [empty]

noncomputable section

/-- The reciprocal of the resolution at distance `k` for starting resolution `q`. -/
def invRes (q : ℝ) (k : ℕ) : ℝ := 2 ^ (k / 2) / q

/-- The contribution from one direction. Uniqueness of records makes
this a sum with at most one nonzero term. -/
def charge (H h K r : ℕ) (right : Bool) (q : ℝ) : ℝ :=
  ∑ i ∈ range K, if Records H h K r right (i + 1) then invRes q (i + 1) else 0

/-- The local penalty per unit of absolute weight at an address. -/
def penalty (H h K r : ℕ) (q : ℝ) : ℝ :=
  36 * (1 / q + charge H h K r false q + charge H h K r true q)

theorem charge_nonneg (H h K r : ℕ) (right : Bool) {q : ℝ} (hq : 0 < q) :
    0 ≤ charge H h K r right q := by
  apply sum_nonneg
  intro i _
  unfold invRes
  split <;> positivity

theorem penalty_nonneg (H h K r : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ penalty H h K r q := by
  unfold penalty
  have hl := charge_nonneg H h K r false hq
  have hr := charge_nonneg H h K r true hq
  positivity

theorem Records.charge_eq {H h K r k : ℕ} {right : Bool} (hr : Records H h K r right k)
    (q : ℝ) : charge H h K r right q = invRes q k := by
  have hk := hr.1
  have hk' := hr.2.1
  unfold charge
  rw [sum_eq_single_of_mem (k - 1) (mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel hk, if_pos hr]
  · intro j _ hj
    exact if_neg (fun h => hj (by have := Records.unique h hr; omega))

/-- The penalty covers all three corrections charged at a recorded
distance or in the block of the cut itself. -/
theorem le_penalty {H h K r k : ℕ} {q : ℝ} (hq : 0 < q)
    (hk : k = 0 ∨ ∃ right, Records H h K r right k) :
    36 * 2 ^ (k / 2) / q ≤ penalty H h K r q := by
  unfold penalty
  have hl := charge_nonneg H h K r false hq
  have hr := charge_nonneg H h K r true hq
  have hp : 0 ≤ 1 / q := by positivity
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases hk with rfl | ⟨right, hrec⟩
  · norm_num
    linarith
  · change invRes q k ≤ _
    rw [← hrec.charge_eq q]
    cases right <;> linarith

def factor (i : ℕ) : ℝ := 2 ^ ((i + 1) / 2) / 2 ^ i

private theorem factor_two (i : ℕ) : factor (i + 2) = factor i / 2 := by
  unfold factor
  rw [show (i + 2 + 1) / 2 = (i + 1) / 2 + 1 by omega, pow_succ, pow_add]
  field_simp

/-- The unused tail has exact value twice the next two terms. -/
private theorem factor_sum (K : ℕ) :
    (∑ i ∈ range K, factor i) + 2 * (factor K + factor (K + 1)) = 4 := by
  induction K with
  | zero => norm_num [factor]
  | succ K ih =>
    rw [sum_range_succ, factor_two K]
    linarith

theorem sum_factor_le (K : ℕ) : (∑ i ∈ range K, factor i) ≤ 4 := by
  have h : ∀ i, 0 ≤ factor i := fun i => by unfold factor; positivity
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg (h K) (h (K + 1))))) (factor_sum K).le

theorem sum_charge_le (H h K R : ℕ) (right : Bool) {q : ℝ} (hq : 0 < q) :
    (∑ c ∈ range (2 ^ H), charge H h K (R + c) right q) ≤ (2 : ℝ) ^ H * (4 / q) := by
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range K, (2 : ℝ) ^ H / q * factor i := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      let A := (range (2 ^ H)).filter (fun c => Records H h K (R + c) right (i + 1))
      have hc : (A.card : ℝ) * 2 ^ i ≤ 2 ^ H := by
        exact_mod_cast record_count H h K R i right
      calc
        _ ≤ ((2 : ℝ) ^ H / 2 ^ i) * invRes q (i + 1) := by
          exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hc)
            (by unfold invRes; positivity)
        _ = _ := by unfold invRes factor; ring
    _ = (2 : ℝ) ^ H / q * (∑ i ∈ range K, factor i) := (mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ H / q * 4 := mul_le_mul_of_nonneg_left (sum_factor_le K) (by positivity)
    _ = _ := by ring

/-- Averaging over the same shifts for all addresses bounds the mean
penalty by `324/q` per unit of weight. No independence is needed. -/
theorem sum_penalty_le (H h K R : ℕ) {q : ℝ} (hq : 0 < q) :
    (∑ c ∈ range (2 ^ H), penalty H h K (R + c) q) ≤ (2 : ℝ) ^ H * (324 / q) := by
  unfold penalty
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  have hl := sum_charge_le H h K R false hq
  have hr := sum_charge_le H h K R true hq
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl _) hl) hr) (by norm_num : (0 : ℝ) ≤ 36)).trans_eq (by ring)

end

end IntervalSums.Shift
