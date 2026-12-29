/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactEnergy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted moments of the endpoint events

Each affected query can be charged to one incident ordered pair.
Summation over heights uses only the disjoint query height classes.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

theorem event_covered (h : ℕ) (hM : 0 < M) (l : Fin (Full.cap m)) (v : I) :
    (if d.levels.height v = h then d.μ v * error R d m M l.val v ^ M else 0) ≤
      ∑ b, ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, item R d h M l b i j v := by
  have hn : 0 ≤ ∑ b, ∑ i ∈ R.occupied h, ∑ j ∈ R.occupied h, item R d h M l b i j v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => item_nonneg _ _ _ _ _ _ _ _ _
  split
  · rename_i he
    rw [error,dif_pos l.isLt]
    split
    · rename_i ho
      obtain ⟨b,i,j,hi,hj,hp,hf⟩ := ho
      rw [he] at hi hj hp hf
      rw [one_pow,mul_one]
      have hh : item R d h M l b i j v = d.μ v := by
        rw [item,if_pos ⟨hp,hf⟩,Heights.weight,if_pos he,abs_of_nonneg (d.nonneg v)]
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
    rw [zero_pow hM.ne',mul_zero]
    exact hn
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

theorem total_mass (hd : ∑ v, d.μ v = 1) : ∑ h ∈ range (H+1), d.mass h = 1 := by
  unfold Heights.mass
  rw [sum_comm,← hd]
  exact sum_congr rfl fun v _ => by
    rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (d.levels.height_le v)))]

theorem total_factor (hn : 0 < n) (hd : ∑ v, d.μ v = 1)
    (M : ℕ) (l : Fin (Full.cap m)) :
    (∑ h ∈ range (H+1), ∑ _ : Bool, factor d h M l * (20 * n * frequency l.val)) =
       160 * frequency l.val * unitError (2^m) l.val ^ M := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  simp only [factor,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← mul_sum,← sum_mul,← sum_div,← mul_sum,total_mass d hd,resolution_eq l.isLt,unitError,div_pow,div_pow]
  field_simp
  ring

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
    volume_mean d L hn hw hl hs (Nat.le_of_lt_succ (mem_range.mp hh)) M l b

end
end IntervalSums.TurnRead.Physical.Certification
