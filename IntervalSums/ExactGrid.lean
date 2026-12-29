/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact cell tests on short instances

With zero address weights the grid coordinate is the cut number. A cell
step of at most one then gives the same comparison on every pair of
integer positions. This applies also to the two endpoint tests, with no
strict slack required at step one.
-/
namespace IntervalSums
open Finset
noncomputable section

namespace Rounding.Meeting
open Grid

variable {D : Type} [Fintype D] {n m : ℕ} {B : Meeting}
    (cuts : Fin 3 → D → ℕ)

theorem coord_unweighted (n t : ℕ) :
    coord n (fun _ => 0) cuts t = (t : ℝ) := by
  simp [coord, total]

/-- Every meeting fits inside a dyadic interval of length at most the
minimum grid resolution, including a one-cut meeting at the right end. -/
theorem step_le_one (hb : B.Valid n) (hm : n+1 ≤ 2^m) (k : ℕ) :
    B.g n (fun _ => 0) cuts / cells ((2:ℝ)^m) k ≤ 1 := by
  have hg : B.g n (fun _ => 0) cuts ≤ (2:ℝ)^m := by
    unfold g width
    apply pow_le_pow_right₀ (by norm_num)
    unfold exponent
    apply Nat.find_min'
    rw [coord_unweighted, coord_unweighted]
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    exact_mod_cast (Nat.succ_le_succ hb.bounded).trans hm
  have hR : 0 < (cells ((2:ℝ)^m) k : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  rw [div_le_iff₀ hR, one_mul]
  have hs : (1:ℝ) ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  exact hg.trans ((le_mul_of_one_le_right (by positivity) hs).trans (Nat.le_ceil _))

theorem hit_exact (hb : B.Valid n) (hm : n+1 ≤ 2^m) (k : ℕ)
    (p : Fin 96) (d : D) (i : Fin 3) (ν : ℕ) (hν : ν ≤ B.q) :
    B.hit n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d true i ν ↔
      B.hit n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d false i ν := by
  let t := B.mark p i ν
  let T := coord n (fun _ => 0) cuts
  let G := B.g n (fun _ => 0) cuts
  let Δ := G / cells ((2:ℝ)^m) k
  let O := origin G (T B.lo)
  have hg : 0 < G := width_pos _
  have hR : 0 < cells ((2:ℝ)^m) k := Nat.ceil_pos.mpr (by positivity)
  have hd : 0 < Δ := div_pos hg (Nat.cast_pos.mpr hR)
  have hs : Δ ≤ 1 := step_le_one cuts hb hm k
  have ho : O ≤ T t := (origin_bounds (coord_nonneg ..) hg).1.trans
    ((coord_strictMono ..).monotone (hb.inside p i ν hν).1)
  obtain ⟨hl,hu⟩ := cell_bounds ho hd
  change rounded O Δ (T t) ≤ T (cuts i d) ↔ t ≤ cuts i d
  constructor
  · intro h
    have he : T t < T (cuts i d)+1 := hu.trans_le (add_le_add h hs)
    simp only [T,coord_unweighted] at he
    exact Nat.le_of_lt_succ (by exact_mod_cast he)
  · exact fun h => hl.trans ((coord_strictMono ..).monotone h)

theorem eval_exact (hb : B.Valid n) (hm : n+1 ≤ 2^m) (k : ℕ)
    (p : Fin 96) (d : D) (z : Slot) :
    B.eval n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d z true =
      B.eval n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d z false := by
  classical
  have h := hit_exact cuts hb hm k p d
  have hr : B.rank n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d z true =
      B.rank n (fun _ => 0) cuts (cells ((2:ℝ)^m) k) p d z false := by
    funext i
    unfold rank
    congr 2
    exact sum_congr rfl fun ν hν =>
      if_congr (h i _ (by have := mem_range.mp hν; omega)) rfl rfl
  unfold eval raw
  rw [hr]
  refine if_congr ?_ rfl rfl
  unfold accept
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ =>
    and_congr (h i _ (Nat.zero_le _)) (not_congr (h i _ le_rfl))

end Rounding.Meeting

variable {n H : ℕ} {A S I D : Type} [Fintype D]

theorem Rounding.Layout.exact_grid {M : Type} {Y : Rounding.Layout M D}
    {P : Instance n A S I D} {L : Levels I H} {X : RankData n H} {m : ℕ}
    (hy : Y.Correct P L X m) (hm : n+1 ≤ 2^m) (d : D) :
    Y.value P L m (fun _ => 0) true d = X.full P L m d := by
  rw [← value_exact hy (fun _ => 0)]
  have he (h : ℕ) : atHeight (fun _ => 0) (RankData.level P L) h = fun _ => 0 := by
    funext t
    simp [atHeight]
  simp only [value,evaluation,he]
  refine congrArg (_ + ·) (sum_congr rfl fun k hk => sum_congr rfl fun u hu =>
    sum_congr rfl fun p _ => ?_)
  exact Meeting.eval_exact _ ((hy.valid _ (Nat.lt_succ_of_le (L.height_le _)) _
    (mem_range.mp hk)).valid _ hu) hm k p d _

namespace Geometry
variable (P : Instance n A S I D) (L : Levels I H) (X : RankData n H) (m : ℕ)

theorem exact_grid_of_le (hm : n+1 ≤ 2^m) (d : D) :
    (layout P L X m).value P L m (fun _ => 0) true d = X.full P L m d :=
  Rounding.Layout.exact_grid (layout_correct P L X m) hm d

theorem exact_grid (hm : 2*(n+1) ≤ 2^m) (d : D) :
    (layout P L X m).value P L m (fun _ => 0) true d = X.full P L m d :=
  exact_grid_of_le P L X m (by omega) d

end Geometry
end
end IntervalSums
