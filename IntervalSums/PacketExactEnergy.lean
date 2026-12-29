/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactEvent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the failed certificates at a fixed height

At a fixed direction and distance each block participates as a
source at most once and as a target at most once. The endpoint mass
is therefore paid by the two sums of tagged coordinate lengths.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

omit [Fintype I] in
private theorem bound_row (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ i j, f i → f j → i = j) (p : Prop) [Decidable p] (hp : ∀ i, f i → p)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ s, if f i then x else 0) ≤ if p then x else 0 := by
  by_cases he : ∃ i ∈ s, f i
  · obtain ⟨i,hi,h⟩ := he
    rw [if_pos (hp i h),sum_eq_single_of_mem i hi (fun j _ hn =>
      if_neg (fun h' => hn (hf j i h' h))),if_pos h]
  rw [sum_eq_zero (fun i hi => if_neg (fun h => he ⟨i,hi,h⟩))]
  split <;> simp [hx]

theorem pair_lengths (h m k : ℕ) (b : Bool) :
    (∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h,
      if Paired H h m k b i j then lengthAt R d h i + lengthAt R d h j else 0) ≤
      taggedLength R d h m k (!b) + taggedLength R d h m k b := by
  have he (i j : ℕ) :
      (if Paired H h m k b i j then lengthAt R d h i + lengthAt R d h j else 0) =
      (if Paired H h m k b i j then lengthAt R d h i else 0) +
      (if Paired H h m k b i j then lengthAt R d h j else 0) := by split <;> simp
  simp only [he,sum_add_distrib]
  apply add_le_add
  · refine sum_le_sum fun i _ =>
      bound_row _ (Paired H h m k b i) ?_ _ (fun _ h => h.1)
        (zero_le_one.trans (lengthAt_pos R d h i))
    intro j j' h h'
    have h₁ := h.2.2
    have h₂ := h'.2.2
    split_ifs at h₁ h₂ <;> omega
  · rw [sum_comm]
    refine sum_le_sum fun j _ =>
      bound_row _ (fun i => Paired H h m k b i j) ?_ _ (fun _ h => h.2.1)
        (zero_le_one.trans (lengthAt_pos R d h j))
    intro i i' h h'
    have h₁ := h.2.2
    have h₂ := h'.2.2
    split_ifs at h₁ h₂ <;> omega

def item (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) (v : I) :=
  if Paired H h m l.val b i j ∧ missing R d h i j l M (v,b)
  then |d.weight h (v,b)| else 0

def factor (h M : ℕ) (l : Fin (Full.cap m)) :=
  4 * d.mass h / (n * (Full.resolution m l.val : ℝ)^M)

theorem mass_nonneg (h : ℕ) : 0 ≤ d.mass h :=
  sum_nonneg fun i _ => by split <;> first | exact d.nonneg i | exact le_rfl

theorem factor_nonneg (h M : ℕ) (l : Fin (Full.cap m)) : 0 ≤ factor d h M l :=
  div_nonneg (mul_nonneg (by norm_num) (mass_nonneg d h)) (by positivity)

theorem item_nonneg (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) (v : I) :
    0 ≤ item R d h M l b i j v := by
  unfold item
  split <;> simp [abs_nonneg]

theorem item_le (hn : 0 < n) (hw : d.weighted = true)
    (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) (i j : ℕ) :
    (∑ v, item R d h M l b i j v) ≤ factor d h M l *
      if Paired H h m l.val b i j then lengthAt R d h i + lengthAt R d h j else 0 := by
  by_cases hp : Paired H h m l.val b i j
  · rw [if_pos hp]
    rcases (mass_nonneg d h).eq_or_lt with hz|hh
    · have h₀ (v : I) : d.weight h (v,b) = 0 :=
        (sum_eq_zero_iff_of_nonneg (s := (univ : Finset I))
          (f := fun i => if d.levels.height i = h then d.μ i else 0)
          (fun i _ => by split <;> first | exact d.nonneg i | exact le_rfl)).mp hz.symm v (mem_univ _)
      simp [factor,← hz,item,h₀]
    · have he := missing_weight R d h i j l M hn hw hh
      rw [Fintype.sum_prod_type] at he
      refine le_trans (sum_le_sum (fun v _ => ?_)) (he.trans ?_)
      · simp only [item,hp,true_and]
        exact single_le_sum (f := fun b => if missing R d h i j l M (v,b)
          then |d.weight h (v,b)| else 0) (fun _ _ => by split <;> simp [abs_nonneg]) (mem_univ b)
      have hg : widthAt R d h i j ≤ 2 * (lengthAt R d h i + lengthAt R d h j) :=
        (widthAt_le R d h i j).trans (mul_le_mul_of_nonneg_left
          (max_le (le_add_of_nonneg_right (zero_le_one.trans (lengthAt_pos R d h j)))
            (le_add_of_nonneg_left (zero_le_one.trans (lengthAt_pos R d h i)))) (by norm_num))
      unfold factor
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hg hh.le]
  simp [item,hp]

def volume (h M : ℕ) (l : Fin (Full.cap m)) (b : Bool) :=
  ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, ∑ v, item R d h M l b i j v

theorem volume_le (hn : 0 < n) (hw : d.weighted = true) (h M : ℕ)
    (l : Fin (Full.cap m)) (b : Bool) :
    volume R d h M l b ≤ factor d h M l *
      (taggedLength R d h m l.val (!b) + taggedLength R d h m l.val b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_lengths R d h m l.val b)
    (factor_nonneg d h M l))
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => item_le R d hn hw h M l b i j

theorem volume_mean (hn : 0 < n) (hw : d.weighted = true) (hl : L.Normal)
    (hs : Shifts L m) (hh : h ≤ H) (M : ℕ) (l : Fin (Full.cap m)) (b : Bool) :
    L.avg (fun R => volume R d h M l b) ≤ factor d h M l * (20 * n * frequency l.val) := by
  refine (L.avg_mono (g := fun R => factor d h M l *
    (taggedLength R d h m l.val (!b) + taggedLength R d h m l.val b))
    (fun ω _ => volume_le (L.draw ω) d hn hw h M l b)).trans ?_
  have he (f : RankData n H → ℝ) : L.avg (fun R => factor d h M l * f R) =
      factor d h M l * L.avg f := by
    rw [Law.avg,Law.avg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,L.avg_add]
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg d h M l)
  exact (add_le_add (taggedLength_mean d L hn hl hs hh l.isLt.le (!b))
    (taggedLength_mean d L hn hl hs hh l.isLt.le b)).trans_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Certification
