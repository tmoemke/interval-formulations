/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted moments of the ambiguous mark counts

Each query attaining a positive maximum is charged to a single
incident ordered pair, at its own height and meeting distance.
-/
namespace IntervalSums.TurnRead.Physical.Ambiguity
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor Certification
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))


def item (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) (v : I) :=
  if Paired H h m l.val b i j
  then |d.weight h (v,b)| * size R d h M l i j (v,b) ^ M else 0

theorem item_nonneg (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) (v : I) :
    0 ≤ item R d h M l b i j v := by
  unfold item size
  split <;> positivity

theorem item_le (hn : 0 < n) (hw : d.weighted = true)
    (h : ℕ) (hM : 0 < M) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) :
    (∑ v, item R d h M l b i j v) ≤ factor d h M l *
      if Paired H h m l.val b i j then lengthAt R d h i + lengthAt R d h j else 0 := by
  by_cases hp : Paired H h m l.val b i j
  · rw [if_pos hp]
    rcases (Certification.mass_nonneg d h).eq_or_lt with hz|hh
    · have h₀ (v : I) : d.weight h (v,b) = 0 :=
        (sum_eq_zero_iff_of_nonneg (s := (univ : Finset I))
          (f := fun i => if d.levels.height i = h then d.μ i else 0)
          (fun i _ => by split <;> first | exact d.nonneg i | exact le_rfl)).mp hz.symm v (mem_univ _)
      simp [factor,← hz,item,h₀]
    · have he := pair_weight R d h i j l hn hw hh hM
      rw [Fintype.sum_prod_type] at he
      refine le_trans (sum_le_sum (fun v _ => ?_)) (he.trans ?_)
      · rw [item,if_pos hp]
        exact single_le_sum (f := fun b =>
          |d.weight h (v,b)| * size R d h M l i j (v,b) ^ M)
          (fun _ _ => by dsimp only [size]; positivity) (mem_univ b)
      have hg : widthAt R d h i j ≤ 2 * (lengthAt R d h i + lengthAt R d h j) :=
        (widthAt_le R d h i j).trans (mul_le_mul_of_nonneg_left
          (max_le (le_add_of_nonneg_right (zero_le_one.trans (lengthAt_pos R d h j)))
            (le_add_of_nonneg_left (zero_le_one.trans (lengthAt_pos R d h i)))) (by norm_num))
      unfold factor
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hg hh.le,
        mul_nonneg hh.le (show 0 ≤ widthAt R d h i j from (IntervalSums.Grid.width_pos _).le)]
  simp [item,hp]

def volume (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) :=
  ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, ∑ v, item R d h M l b i j v

theorem volume_le (hn : 0 < n) (hw : d.weighted = true) (h : ℕ) (hM : 0 < M)
    (l : Fin (Full.cap m)) (b : Bool) :
    volume R d h M l b ≤ factor d h M l *
      (taggedLength R d h m l.val (!b) + taggedLength R d h m l.val b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_lengths R d h m l.val b)
    (factor_nonneg d h M l))
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => item_le R d hn hw h hM l b i j

theorem volume_mean (hn : 0 < n) (hw : d.weighted = true) (hl : L.Normal)
    (hs : Shifts L m) (hh : h ≤ H) (hM : 0 < M) (l : Fin (Full.cap m)) (b : Bool) :
    L.avg (fun R => volume R d h M l b) ≤ factor d h M l * (20 * n * frequency l.val) := by
  refine (L.avg_mono (g := fun R => factor d h M l *
    (taggedLength R d h m l.val (!b) + taggedLength R d h m l.val b))
    (fun ω _ => volume_le (L.draw ω) d hn hw h hM l b)).trans ?_
  have he (f : RankData n H → ℝ) : L.avg (fun R => factor d h M l * f R) =
      factor d h M l * L.avg f := by
    rw [Law.avg,Law.avg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,L.avg_add]
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg d h M l)
  exact (add_le_add (taggedLength_mean d L hn hl hs hh l.isLt.le (!b))
    (taggedLength_mean d L hn hl hs hh l.isLt.le b)).trans_eq (by ring)

theorem event_covered (h : ℕ) (hM : 0 < M) (l : Fin (Full.cap m)) (v : I) :
    (if d.levels.height v = h then d.μ v * error R d m M l.val v ^ M else 0) ≤
      ∑ b, ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, item R d h M l b i j v := by
  have hn : 0 ≤ ∑ b, ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, item R d h M l b i j v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => item_nonneg _ _ _ _ _ _ _ _ _
  split
  · rename_i he
    rcases (error_nonneg R d m M l.val v).eq_or_lt with hz|ho
    · rw [← hz,zero_pow hM.ne',mul_zero]
      exact hn
    obtain ⟨b,j,hj,hp,hf⟩ := attains R d M l v ho
    rw [he] at hj hp hf
    let i := R.index h (endpoint d v b)
    have hi : i ∈ R.occupied h := R.index_mem ..
    have hh : item R d h M l b i j v = d.μ v * error R d m M l.val v ^ M := by
      rw [item,if_pos hp,Heights.weight,if_pos he,abs_of_nonneg (d.nonneg v),hf]
    rw [← hh]
    apply le_trans _ (single_le_sum (f := fun b =>
      ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, item R d h M l b i j v)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        item_nonneg _ _ _ _ _ _ _ _ _) (mem_univ b))
    apply le_trans _ (single_le_sum (f := fun i =>
      ∑ j ∈ R.occupied h, item R d h M l b i j v)
      (fun _ _ => sum_nonneg fun _ _ => item_nonneg _ _ _ _ _ _ _ _ _) hi)
    exact single_le_sum (f := fun j => item R d h M l b i j v)
      (fun _ _ => item_nonneg _ _ _ _ _ _ _ _ _) hj
  exact hn

theorem event_sum (h : ℕ) (hM : 0 < M) (l : Fin (Full.cap m)) :
    (∑ v, if d.levels.height v = h then d.μ v * error R d m M l.val v ^ M else 0) ≤
      ∑ b, volume R d h M l b := by
  refine (sum_le_sum (fun v _ => event_covered R d h hM l v)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem event_total (hM : 0 < M) (l : Fin (Full.cap m)) :
    (∑ v, d.μ v * error R d m M l.val v ^ M) ≤
      ∑ h ∈ range (H+1), ∑ b, volume R d h M l b := by
  refine le_trans ?_ (sum_le_sum (fun h _ => event_sum R d h hM l))
  rw [sum_comm]
  exact sum_le_sum fun v _ => by
    rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (d.levels.height_le v)))]

theorem mean_total (hn : 0 < n) (hw : d.weighted = true) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M) (l : Fin (Full.cap m)) :
    (∑ v, d.μ v * L.avg (fun R => error R d m M l.val v ^ M)) ≤
       160 * frequency l.val * unitError (2^m) l.val ^ M := by
  rw [← L.avg_weighted_sum univ d.μ (fun v R => error R d m M l.val v ^ M),
    ← total_factor d hn hd M l]
  refine (L.avg_mono (g := fun R =>
    ∑ h ∈ range (H+1), ∑ b, volume R d h M l b)
    (fun ω _ => event_total (L.draw ω) d hM l)).trans ?_
  have he {J : Type} (s : Finset J) (f : J → RankData n H → ℝ) :
      L.avg (fun R => ∑ j ∈ s, f j R) = ∑ j ∈ s, L.avg (f j) := by
    simp only [Law.avg,mul_sum]
    exact sum_comm
  rw [he (range (H+1)) (fun h R => ∑ b, volume R d h M l b)]
  refine sum_le_sum fun h hh => ?_
  rw [L.avg_sum (fun b R => volume R d h M l b)]
  exact sum_le_sum fun b _ =>
    volume_mean d L hn hw hl hs (Nat.le_of_lt_succ (mem_range.mp hh)) hM l b

end
end IntervalSums.TurnRead.Physical.Ambiguity
