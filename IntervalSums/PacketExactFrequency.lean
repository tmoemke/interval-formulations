/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExact
public import IntervalSums.AnchorEnergy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Frequency of endpoint incidence and covered lengths

At a fixed height a shift record is constant over a whole block.
Thus the expected total length of the marked blocks is bounded by
summing the shift probabilities separately on the physical increments.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

def Shifts (m : ℕ) := ∀ (h : ℕ), h ≤ H → ∀ t : Fin (n+1),
  ShiftInequalities L.weight (fun ω => (L.draw ω).r t) H h (Full.cap m)

def tagged (H h m k : ℕ) (b : Bool) (i : ℕ) :=
  k = 0 ∨ Shift.Records H h (Full.cap m) (i * 2^h) b k

omit [Fintype I] in
theorem tag_test (b : Bool) (t : Fin (n+1)) :
    tagged H h m k b (R.index h t) ↔
      k = 0 ∨ Shift.Records H h (Full.cap m) (R.r t) b k := by
  simp only [tagged,Shift.Records,Nat.mul_div_cancel _ (Nat.two_pow_pos h),RankData.index]

omit [Fintype I] in
theorem tag_mean (hn : L.Normal) (hs : Shifts L m) (hh : h ≤ H) (hk : k ≤ Full.cap m)
    (b : Bool) (t : Fin (n+1)) :
    L.avg (fun R => if tagged H h m k b (R.index h t) then 1 else 0) ≤ 2 * frequency k := by
  cases k with
  | zero =>
    simp only [tagged,true_or,if_true,L.avg_const hn]
    norm_num [frequency]
  | succ k =>
    refine le_trans ?_ ((hs h hh t b k hk).trans_eq ?_)
    · refine le_of_eq (sum_congr rfl fun ω _ => ?_)
      simp only [tag_test,Nat.succ_ne_zero,false_or,mul_ite,mul_one,mul_zero]
    · rw [frequency,pow_succ]
      field_simp

def increment (h : ℕ) (t : Fin (n+1)) := d.T h (t.val+1) - d.T h t.val

theorem increment_nonneg (h : ℕ) (t : Fin (n+1)) : 0 ≤ increment d h t :=
  sub_nonneg.mpr ((d.separated h).strict.monotone (Nat.le_succ _))

theorem increment_total (hn : 0 < n) (h : ℕ) : ∑ t, increment d h t ≤ 5 * n := by
  have he := Fin.sum_univ_eq_sum_range (fun t => d.T h (t+1) - d.T h t) (n+1)
  rw [sum_range_sub,d.start,sub_zero] at he
  exact he.trans_le (d.stop h hn)

theorem length_sum {i : ℕ} (hi : i ∈ R.occupied h) :
    lengthAt R d h i = ∑ t, if R.index h t = i then increment d h t else 0 := by
  let B := R.block h i
  let f := fun t => d.T h (t+1) - d.T h t
  have he : (range (n+1)).filter (fun t => B.lo ≤ t ∧ t ≤ B.hi) =
      range (B.hi+1) \ range B.lo := by
    ext x
    have hu : B.hi ≤ n := R.block_hi _ _
    simp only [mem_filter,mem_range,mem_sdiff]
    omega
  have hv := sum_sdiff (f := f) (range_mono (Nat.le_succ_of_le B.nonempty))
  unfold f at hv
  rw [sum_range_sub,sum_range_sub] at hv
  have ht := Fin.sum_univ_eq_sum_range
    (fun t => if B.lo ≤ t ∧ t ≤ B.hi then f t else 0) (n+1)
  conv_rhs at ht => rw [← sum_filter,he]
  refine Eq.trans ?_ (show (∑ t : Fin (n+1), if B.lo ≤ t.val ∧ t.val ≤ B.hi then f t.val else 0) =
      ∑ t, if R.index h t = i then increment d h t else 0 from
    sum_congr rfl fun t _ => if_congr (R.mem_block hi t) rfl rfl)
  rw [ht]
  unfold f
  change d.T h (B.hi+1) - d.T h B.lo = _
  linarith

def taggedLength (h m k : ℕ) (b : Bool) :=
  ∑ i ∈ R.occupied h, if tagged H h m k b i then lengthAt R d h i else 0

theorem taggedLength_eq (h m k : ℕ) (b : Bool) :
    taggedLength R d h m k b =
      ∑ t, increment d h t * if tagged H h m k b (R.index h t) then 1 else 0 := by
  let f := fun i t => if R.index h t = i then
    increment d h t * if tagged H h m k b i then (1:ℝ) else 0 else 0
  calc
    _ = ∑ i ∈ R.occupied h, ∑ t, f i t := by
      refine sum_congr rfl fun i hi => ?_
      rw [length_sum R d hi]
      by_cases hg : tagged H h m k b i <;> simp [f,hg]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_eq_single_of_mem (R.index h t) (R.index_mem _ _) (fun i _ he => if_neg (Ne.symm he))]
      exact if_pos rfl

theorem taggedLength_mean (hn : 0 < n) (hl : L.Normal) (hs : Shifts L m) (hh : h ≤ H)
    (hk : k ≤ Full.cap m) (b : Bool) :
    L.avg (fun R => taggedLength R d h m k b) ≤ 5 * n * (2 * frequency k) := by
  simp_rw [taggedLength_eq]
  rw [L.avg_weighted_sum univ (increment d h)
    (fun t R => if tagged H h m k b (R.index h t) then 1 else 0)]
  refine (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (tag_mean L hl hs hh hk b t) (increment_nonneg d h t)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (increment_total d hn h) (by unfold frequency; positivity)

end
end IntervalSums.TurnRead.Physical.Certification
