/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UpperOverhead
public import IntervalSums.UpperCapacity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size conversion for Theorem 1

The two estimates are conditional on the indexing costs of the
construction. The variables `a`, `b`, `c`, `G` and `d` stand for
absolute constants. They are quantified before all input parameters.
A polynomial power of the table size, including the cost of comparing
pairs of entries, is absorbed into the same final constant.
-/

namespace IntervalSums.Upper
open Lower Mixed
noncomputable section

def shortConstant (a b : ℕ) (c G : ℝ) : ℝ :=
  (572000000 * c * G + 81000000 + (1 + 6*(b:ℝ))^b) * 2^(a+1)

variable {a b n N : ℕ} {p : Exponent} {Q c G d : ℝ}

theorem small_bound (a b : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (h : beta p n Q ≤ Real.sqrt Q)
    (B : Tables (moment p n Q) (height a Q) c G) (hc : 0 ≤ c) (hG : 1 ≤ G) :
    B.bits + overhead (moment p n Q) (height a Q) b ≤ shortConstant a b c G * target p n N Q := by
  have hp := zero_lt_one.trans_le hQ
  have hP := (small_moment hQ h).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hr := resolution_rate a p hn hN hQ
  have hq := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(height a Q))
    (rate_one p n hp)).trans hr
  have hs := (B.total hp hc hG).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have ht := (overhead_bound b hP).trans (mul_le_mul_of_nonneg_left hq (by positivity))
  exact (add_le_add hs ht).trans_eq (by unfold shortConstant; ring)

/-- The indexing budget in the two regimes. The integer d is not
required here. A fixed real multiple also admits a uniform polynomial
degree after rounding up. -/
def Indexed (p : Exponent) (n N : ℕ) (Q : ℝ) (a b : ℕ) (c G d : ℝ) (S : ℕ) : Prop :=
  (Real.sqrt Q ≤ beta p n Q ∧
    (S:ℝ) ≤ (2:ℝ) ^ (d * (logTwo N + uniformBits n (height a Q)))) ∨
  (beta p n Q ≤ Real.sqrt Q ∧
    ∃ B : Tables (moment p n Q) (height a Q) c G,
      (S:ℝ) ≤ (2:ℝ) ^ (d * (logTwo N + B.bits + overhead (moment p n Q) (height a Q) b)))

theorem indexed_bits {S : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q)
    (hc : 0 ≤ c) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hi : Indexed p n N Q a b c G d S) :
    (S:ℝ) ≤ (2:ℝ) ^ (d * (1 + max (uniformConstant a) (shortConstant a b c G)) *
      target p n N Q) := by
  have hp := target_pos p hn hN hQ
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have he : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  rw [mul_assoc,add_mul,one_mul]
  rcases hi with ⟨h,hs⟩|⟨h,B,hs⟩
  · apply hs.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (add_le_add he
      ((uniform_bound a hn hN hQ h).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le))) hd
  apply hs.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add he
    ((small_bound a b hn hN hQ h B hc hG).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le))) hd

theorem separate_input (p : Exponent) (hn : 2 ≤ n) (hN : n ≤ N) (hQ : 1 ≤ Q) (C : ℝ) :
    (2:ℝ) ^ (C * target p n N Q) ≤
      (2:ℝ) ^ (⌈C⌉₊ * (Q * rate p n Q)) * (N:ℝ)^⌈C⌉₊ := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (target_pos p hn hN hQ).le)).trans
  rw [target,mul_add,Real.rpow_add (by norm_num : (0:ℝ) < 2),
    mul_comm (⌈C⌉₊:ℝ) (logTwo N),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    exp_log hp]

/-- The arithmetic of the advertised size bound, uniformly in the
exponent including infinity, with no condition on how n compares to Q. -/
theorem size_bound (a b : ℕ) {c G d : ℝ} (hc : 0 ≤ c) (hG : 1 ≤ G) (hd : 0 ≤ d) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ) (S : ℕ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      Indexed p n N Q a b c G d S →
      (S:ℝ) ≤ (2:ℝ) ^ (C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  refine ⟨⌈d * (1 + max (uniformConstant a) (shortConstant a b c G))⌉₊,?_⟩
  intro p n N Q S hn hN hQ hi
  exact (indexed_bits hn hN hQ hc hG hd hi).trans (separate_input p hn hN hQ _)

/-- For n ≤ Q the rate is bounded independent of the exponent. -/
theorem short_word (p : Exponent) (hQ : 1 ≤ Q) (hn : (n:ℝ) ≤ Q) :
    rate p n Q ≤ 2 := by
  have hp := zero_lt_one.trans_le hQ
  have h : beta p n Q ≤ logTwo (1 + n/Q) := by
    cases p with
    | one | finite => exact min_le_right ..
    | infty => exact le_rfl
  have hl := log_mono (by positivity) (show (1:ℝ) + n/Q ≤ 2 by
    linarith [(div_le_one hp).mpr hn])
  rw [log_two] at hl
  have hb := beta_nonneg p n hp
  have he := log_mono (by positivity) (show 2 + beta p n Q ≤ (2:ℝ)^2 by linarith)
  rw [log_dyadic] at he
  exact he.trans_eq (by norm_num)

/-- Sum of encoded list costs, seeds, headers, raw positions and
extra requests, or the uniform construction when β exceeds √Q. -/
def entry (p : Exponent) (n N : ℕ) (Q : ℝ) (a b : ℕ)
    (F : AllocationFamily (height a Q)) :=
  if Real.sqrt Q < beta p n Q then logTwo N + uniformBits n (height a Q)
  else logTwo N + (F.tables (moment p n Q)).bits +
    overhead (moment p n Q) (height a Q) b

/-- Direct bound for every allocation obeying the count constraints,
without any real-valued cubic-budget hypotheses on the caller. -/
theorem entry_bound (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      ∀ F : AllocationFamily (height a Q),
        entry p n N Q a b F ≤ C * (Q * logTwo (2 + beta p n Q) + logTwo N) := by
  let C := 1 + max (uniformConstant a) (shortConstant a b Allocation.price 68)
  have hc : 0 < C := by unfold C uniformConstant; positivity
  refine ⟨C,hc,?_⟩
  intro p n N Q hn hN hQ F
  have hp := target_pos p hn hN hQ
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have he : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  change _ ≤ C * target p n N Q
  unfold C entry
  rw [add_mul,one_mul]
  split
  · rename_i h
    exact add_le_add he ((uniform_bound a hn hN hQ h.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le))
  rename_i h
  rw [add_assoc]
  have hs := small_bound a b hn hN hQ (p := p) (not_lt.mp h) (F.tables (moment p n Q))
    (by unfold Allocation.price; positivity) (by norm_num)
  exact add_le_add he (hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le))

/-- The factor d allows polynomial overhead in the number of entries
and a constant number of copies of each budget per tuple. -/
theorem allocated_size (a b : ℕ) (hd : 0 ≤ d) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      ∀ (F : AllocationFamily (height a Q)) (S : ℕ),
      (S:ℝ) ≤ (2:ℝ) ^ (d * entry p n N Q a b F) →
      (S:ℝ) ≤ (2:ℝ) ^ (C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  obtain ⟨K,_,hk⟩ := entry_bound a b
  refine ⟨⌈d*K⌉₊,?_⟩
  intro p n N Q hn hN hQ F S hs
  apply hs.trans
  apply le_trans _ (separate_input p hn hN hQ (d*K))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk p n N Q hn hN hQ F) hd

end
end IntervalSums.Upper
