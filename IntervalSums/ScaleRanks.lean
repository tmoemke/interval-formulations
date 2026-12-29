/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Scale
public import IntervalSums.TreeRanks
public import IntervalSums.RankData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From real input tables to exact integer ranks

One reduction is fixed for the entire instance. It supplies the common
query heights and the integer contribution of every letter independently
of which word is chosen. The error bound holds at every address.
-/

namespace IntervalSums.Scale

open Finset Marks.Tree
noncomputable section

variable {n : ℕ} {A S I D : Type} [Fintype I] (P : Instance n A S I D) {ε : ℝ}

/-- Only the distinct query scales enter the compression. -/
def scales : Finset ℝ := univ.image (fun i => (P.query i).scale)

theorem mem_scales (i : I) : (P.query i).scale ∈ scales P :=
  mem_image_of_mem _ (mem_univ i)

theorem reduce [Nonempty I] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Nonempty (Reduction n (scales P) ε) := by
  apply exists_reduction hn he he' (univ_nonempty.image _)
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact (P.query i).pos

variable (U : Reduction n (scales P) ε)

theorem short : U.H ≤ height n (Fintype.card I) (8 * n / ε) := by
  have hc : (scales P).card ≤ Fintype.card I := card_image_le.trans (card_univ.le)
  exact U.short.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)

/-- The smallest dyadic block covering each rescaled query. -/
def levels : Levels I U.H where
  scale i := U.scale (P.query i).scale
  height i := Nat.clog 2 ⌈U.scale (P.query i).scale⌉₊
  height_le i := by
    apply Nat.clog_le_of_le_pow
    apply Nat.ceil_le.mpr
    push_cast
    exact (U.inRange _ (mem_scales P i)).2
  pos i := zero_lt_one.trans_le (U.inRange _ (mem_scales P i)).1
  upper i := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈U.scale (P.query i).scale⌉₊
  lower i := by
    let s := U.scale (P.query i).scale
    have hs : 1 ≤ s := (U.inRange _ (mem_scales P i)).1
    change (2 : ℝ) ^ Nat.clog 2 ⌈s⌉₊ ≤ 2 * s
    cases e : Nat.clog 2 ⌈s⌉₊ with
    | zero => rw [pow_zero]; linarith
    | succ k =>
      have hk := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (show k < Nat.clog 2 ⌈s⌉₊ by omega)
      have ht := Nat.lt_ceil.mp hk
      push_cast at ht
      rw [pow_succ]
      linarith

variable (x : Word n A)

/-- Integer contributions extended by zero beyond the last position. -/
def contrib (i : ℕ) : ℕ := if hi : i < n then
  U.unit (P.contribution ⟨i, hi⟩ (x ⟨i, hi⟩)) else 0

theorem contrib_at (i : Fin n) : contrib P U x i.val = U.unit (P.contribution i (x i)) := by
  rw [contrib, dif_pos i.isLt]

theorem cumulative_eq (t : ℕ) (ht : t ≤ n) :
    cumulative (contrib P U x) t =
      ∑ i : Fin n, if i.val < t then U.unit (P.contribution i (x i)) else 0 := by
  induction t with
  | zero => simp [cumulative]
  | succ t ih =>
    let j : Fin n := ⟨t, ht⟩
    let f (i : Fin n) := U.unit (P.contribution i (x i))
    have step (i : Fin n) : (if i.val < t + 1 then f i else 0) =
        (if i.val < t then f i else 0) + (if i = j then f i else 0) := by
      by_cases h : i = j
      · subst i
        simp [j]
      · have : i.val ≠ t := fun e => h (Fin.ext e)
        simp only [if_neg h, add_zero, show (i.val < t + 1) = (i.val < t) by apply propext; omega]
    change _ = ∑ i, if i.val < t + 1 then f i else 0
    simp_rw [step]
    rw [sum_add_distrib, Fintype.sum_ite_eq', cumulative, ih (by omega)]
    exact congrArg (_ + ·) (contrib_at P U x j)

theorem fits : cumulative (contrib P U x) n ≤ 2 ^ U.H := by
  rw [cumulative_eq P U x n le_rfl]
  simpa only [Fin.isLt, if_true] using U.fits (fun i => P.contribution i (x i))
    (fun i => P.nonneg i (x i))

def ranks : RankData n U.H where
  r t := cumulative (contrib P U x) t.val
  mono := fun _ _ h => cumulative_mono _ h
  bound t := by
    have ht := (cumulative_mono (contrib P U x) (show t.val ≤ n by omega)).trans (fits P U x)
    have hpos : 0 < 2 ^ U.H := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem ranks_le : ∀ t, (ranks P U x).r t ≤ 2 ^ U.H :=
  fun t => (cumulative_mono _ (show t.val ≤ n by omega)).trans (fits P U x)

private theorem span (f : Fin n → ℝ) (u v : Fin (n+1)) (h : u ≤ v) :
    (∑ i, if i.val < v.val then f i else 0) - (∑ i, if i.val < u.val then f i else 0) =
      ∑ i ∈ univ.filter (fun i : Fin n => u.val ≤ i.val ∧ i.val < v.val), f i := by
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hu : i.val < u.val
  · have hv : i.val < v.val := hu.trans_le h
    simp [hu, hv]
  · simp [hu, le_of_not_gt hu]

/-- Every interval answer, including an empty side of a cut. -/
theorem answer_error (i : I) (u v : Fin (n+1)) (huv : u ≤ v) :
    |answer (P.query i).scale (P.rank x u) (P.rank x v) -
      answer ((levels P U).scale i) ((ranks P U x).r u) ((ranks P U x).r v)| ≤ ε / 4 := by
  let T := univ.filter (fun j : Fin n => u.val ≤ j.val ∧ j.val < v.val)
  have he := U.error (fun j => P.contribution j (x j)) (fun j => P.nonneg j (x j))
    _ (mem_scales P i) T
  rw [Nat.cast_sum] at he
  unfold answer Instance.rank
  rw [span _ u v huv]
  change |_ - clip (((cumulative (contrib P U x) v.val : ℝ) -
    cumulative (contrib P U x) u.val) / _)| ≤ _
  rw [cumulative_eq P U x v.val (by omega), cumulative_eq P U x u.val (by omega)]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [span _ u v huv]
  exact he

/-- The maximum norm charges the two errors only once. -/
theorem score_error (d : D) :
    |P.value x d - (ranks P U x).checked P (levels P U) d| ≤ ε / 4 := by
  let z := P.addr d
  let y := P.query z.index
  unfold Instance.value Instance.atRanks RankData.checked
  apply (z.score.lip (clip_mem _) (clip_mem _) (clip_mem _) (clip_mem _)).trans
  exact max_le (answer_error P U x z.index y.a z.cut z.left)
    (answer_error P U x z.index z.cut y.b z.right)

end
end IntervalSums.Scale
