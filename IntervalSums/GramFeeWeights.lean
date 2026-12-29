/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramFeeReader
public import IntervalSums.GramSiteBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common denominators for both incidence fees

The coefficient 36 in the shift penalty cancels the division by 18.
One common denominator divisible by the basic dyadic resolution
therefore suffices even for the address test.
-/
namespace IntervalSums.Signed.Gram.Incidence
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  TurnRead.Physical.Direct

variable {m d b : ℕ}

def feeBound (m d : ℕ) := (16 + 8 * Full.cap m) * d

private def numerator (H h m r : ℕ) (j : Bool) : ℕ :=
  ∑ i ∈ range (Full.cap m), if Shift.Records H h (Full.cap m) r j (i+1)
    then 2^((i+1)/2) else 0

private theorem numerator_eq (H h m r : ℕ) (j : Bool) :
    cost H h (Full.cap m) r j (2^m) = (numerator H h m r j : ℚ)/2^m := by
  rw [numerator,Automaton.cost,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

private theorem numerator_le (H h m r : ℕ) (j : Bool) :
    numerator H h m r j ≤ Full.cap m * (2^m * 2) := by
  refine (sum_le_card_nsmul _ _ (2^m*2) ?_).trans_eq ?_
  · intro i hi
    have := mem_range.mp hi
    split
    · rw [← pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      unfold Full.cap at *
      omega
    exact Nat.zero_le _
  rw [card_range,smul_eq_mul]

theorem penalty_bound (hd : 0 < d) (hk : 2^m ∣ d) (hb : feeBound m d ≤ b)
    (H h r : ℕ) :
    Bound d 1 b (18 / 2^m - penalty H h (Full.cap m) r (2^m) / 18) := by
  obtain ⟨q,hq⟩ := hk
  let c := numerator H h m r false + numerator H h m r true
  have hc : c*q ≤ 4 * Full.cap m * d := by
    refine (Nat.mul_le_mul_right q (Nat.add_le_add (numerator_le H h m r false)
      (numerator_le H h m r true))).trans_eq ?_
    rw [hq]
    ring
  refine ⟨16*(q:ℤ)-2*((c*q:ℕ):ℤ),?_,?_⟩
  · have hq' : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hd : 0 < 2^m*q)
    rw [penalty,numerator_eq,numerator_eq,hq]
    unfold c
    push_cast
    field_simp
    ring
  have hqd : q ≤ d := by rw [hq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
  apply le_trans _ hb
  unfold feeBound
  rw [mul_assoc 4] at hc
  rw [add_mul 16,mul_assoc 8]
  omega

private theorem anchor_bound (hd : 0 < d) (hk : 2^m ∣ d) (hb : feeBound m d ≤ b) :
    Bound d 1 b (18 / 2^m) := by
  obtain ⟨q,hq⟩ := hk
  have hqd : q ≤ d := by rw [hq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
  refine ⟨18*(q:ℤ),?_,?_⟩
  · have hq' : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hd : 0 < 2^m*q)
    rw [hq]
    push_cast
    field_simp
  simpa using! (Nat.mul_le_mul (by unfold Full.cap; omega : 18 ≤ 16 + 8 * Full.cap m) hqd).trans hb

private theorem price_bound (hd : 0 < d) (hk : 2^m ∣ d) (hb : d ≤ b) (i : ℕ) :
    Bound d 1 b (-(1/2^(m-i))) := by
  obtain ⟨q,hq⟩ := (Nat.pow_dvd_pow 2 (Nat.sub_le m i)).trans hk
  have hqd : q ≤ d := by rw [hq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  refine ⟨-(q:ℤ),?_,by simpa using hqd.trans hb⟩
  have hq' : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hd : 0 < 2^(m-i)*q)
  rw [hq]
  push_cast
  field_simp

private theorem plus_weights {T Q R : Type} {A : Automaton T Q} {B : Automaton T R}
    (ha : Weights A d b) (hb : Weights B d b) : Weights (A.plus B) d b := by
  constructor
  · intro t u
    cases u <;> first | exact ha.leaf _ _ | exact hb.leaf _ _
  · intro t u v
    cases u <;> cases v <;> first | exact ha.unary _ _ _ | exact hb.unary _ _ _ | exact Bound.zero
  · intro t u v w
    cases u <;> cases v <;> cases w <;>
      first | exact ha.split _ _ _ _ | exact hb.split _ _ _ _ | exact Bound.zero
  intro u
  cases u <;> first | exact ha.final _ | exact hb.final _

private theorem sum_weights {T J : Type} {Q : J → Type} [DecidableEq J]
    {A : ∀ i, Automaton T (Q i)}
    (ha : ∀ i, Weights (A i) d b) : Weights (sumOf A) d b := by
  constructor
  · exact fun t u => (ha _).leaf t u.snd
  · intro t u v
    dsimp only [sumOf]
    split
    · exact (ha _).unary _ _ _
    exact Bound.zero
  · intro t u v w
    dsimp only [sumOf]
    split_ifs
    · exact (ha _).split _ _ _ _
    all_goals exact Bound.zero
  exact fun u => (ha _).final u.snd

private theorem scale_weights {T Q : Type} {A : Automaton T Q} {r : ℚ}
    (hd : 0 < d) (hb : d ≤ b) (ha : Bits A) (hr : Bound d 1 b r) :
    Weights (A.scale r) d b := by
  have hw := ha.weights hd hb
  refine ⟨hw.leaf,hw.unary,hw.split,fun i => ?_⟩
  change Bound d 1 b (r * A.final i)
  rcases ha.final i with he|he
  · rw [he,mul_zero]
    exact Bound.zero
  rwa [he,mul_one]


theorem feeTest_weights {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (m M : ℕ) (T : ℕ → ℕ → ℚ)
    (level : I → ℕ) (endpt : I × Bool → ℕ) (cut : Z → Fin (n+1)) (h : Z → ℕ)
    (hd : 0 < d) (hk : 2^m ∣ d) (hb : feeBound m d ≤ b) (j : (I × Bool) ⊕ Z) :
    Weights (feeTest (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      m M T level endpt cut h j).read d b := by
  have he : d ≤ b := (Nat.le_mul_of_pos_left d (show 0 < 16 + 8 * Full.cap m by omega)).trans hb
  cases j with
  | inl j =>
    dsimp only [feeTest,slack,test,anchor,total]
    apply plus_weights
    · exact Weights.constant hd he (anchor_bound hd hk hb)
    apply sum_weights
    intro G
    apply scale_weights hd he (reader_bits G id)
    split
    · exact price_bound hd hk he _
    exact Bound.zero
  | inr z =>
    dsimp only [feeTest,slack,test,penaltySlack]
    apply Weights.readAt hd he
    exact fun _ => penalty_bound hd hk hb _ _ _

end IntervalSums.Signed.Gram.Incidence
