/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Blocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Directional penalties as sums of local charges

The K most recent turns suffice, including when there are fewer than K
ancestors. The height of the state distinguishes a short path from one
whose high bits are zero.
-/
namespace IntervalSums.Turns
open Finset
noncomputable section

def memory (K i : ℕ) : Fin (2^K) := ⟨i % 2^K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def descend {K : ℕ} (u : Fin (2^K)) (right : Bool) :=
  memory K (2*u.val + right.toNat)

theorem descend_eq (K i : ℕ) (b : Bool) :
    descend (K := K) (memory K i) b = memory K (2*i + b.toNat) := by
  apply Fin.ext
  simp only [descend,memory]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]

theorem suffix {k K : ℕ} (hk : k ≤ K) (i : ℕ) :
    (memory K i).val % 2^k = i % 2^k :=
  Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 hk)

theorem records {K k : ℕ} (hk : k ≤ K) (H h r : ℕ) (b : Bool) :
    Shift.Records H h K r b k ↔
      Shift.Records H h K ((memory K (r / 2^h)).val * 2^h) b k := by
  unfold Shift.Records
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h),suffix hk,suffix (Nat.le_trans (Nat.sub_le ..) hk)]

theorem charge (H h K r : ℕ) (b : Bool) (q : ℝ) :
    Shift.charge H h K r b q =
      Shift.charge H h K ((memory K (r / 2^h)).val * 2^h) b q := by
  refine sum_congr rfl fun i hi => ?_
  exact if_congr (records (Nat.succ_le_of_lt (mem_range.mp hi)) _ _ _ _) rfl rfl

def fee (H h K : ℕ) (u : Fin (2^K)) (q : ℝ) :=
  Shift.penalty H h K (u.val * 2^h) q

theorem fee_eq (H h K r : ℕ) (q : ℝ) :
    fee H h K (memory K (r / 2^h)) q = Shift.penalty H h K r q := by
  unfold fee Shift.penalty
  rw [← charge, ← charge]

variable {n H : ℕ} {A S I D : Type} [Fintype D]
    (P : Instance n A S I D) (L : Levels I H) (X : RankData n H) (w : D → ℝ)

def localFee (m h lo hi : ℕ) (u : Fin (2^Full.cap m)) :=
  ∑ d, if RankData.level P L d = h ∧ lo ≤ (P.addr d).cut.val ∧ (P.addr d).cut.val ≤ hi
    then |w d| * fee H h (Full.cap m) u (2^m) else 0

/-- All information in the local fee is available at the block, without
the absolute index or an explicit list of the addresses routed there. -/
theorem sum_fee (m : ℕ) :
    ∑ h ∈ range (H+1), ∑ i ∈ X.occupied h,
      localFee P L w m h (X.block h i).lo (X.block h i).hi (memory _ i) =
    X.penalty P L w m := by
  unfold localFee RankData.penalty budget
  simp_rw [sum_comm (t := (univ : Finset D))]
  refine sum_congr rfl fun d _ => ?_
  let t := (P.addr d).cut
  let h := RankData.level P L d
  rw [sum_eq_single_of_mem h (mem_range.mpr (Nat.lt_succ_of_le (L.height_le _)))]
  · rw [sum_eq_single_of_mem (X.index h t) (X.index_mem h t)]
    · rw [if_pos ⟨rfl,(X.mem_block (X.index_mem h t) t).mpr rfl⟩]
      exact congrArg (|w d| * ·) (fee_eq H h (Full.cap m) (X.r t) _)
    · intro i hi hne
      exact if_neg fun a => hne ((X.mem_block hi t).mp a.2).symm
  · intro j _ hj
    exact sum_eq_zero fun _ _ => if_neg (fun a => hj a.1.symm)

end
end IntervalSums.Turns
