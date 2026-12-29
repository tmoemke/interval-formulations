/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Displacement after coarsening

There is a single common rounding error per score. All disagreement
charges retain their own, possibly finer, pivot spacing.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles
noncomputable section

private theorem scale_floor (x s : ℕ) (hs : 0 < s) :
    (↑(x/s) : ℝ) ≤ x / (s : ℝ) ∧ x / (s:ℝ) ≤ ↑(x/s) + 1 := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self x s,
    by exact_mod_cast (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (x/s)) |>.le⟩

private theorem floors (x y s : ℕ) (hs : 0 < s) :
    |(↑(x/s) : ℝ) - ↑(y/s)| ≤ 1 + |(x:ℝ) - y| / s := by
  have hx := scale_floor x s hs
  have hy := scale_floor y s hs
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s),← abs_div,sub_div]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |(x:ℝ)/s - (y:ℝ)/s|)
  rw [abs_le]
  constructor <;> linarith

variable {l a H : ℕ} {I : Type} (L : Levels I H) (p : Pattern) (i : I) (b : Bool) (v : ℕ)

theorem argument_charge (hl : l ≤ a) (x y : ℕ) {w : ℝ} (hw : |(x:ℝ) - y| ≤ w) :
    let s := (2:ℕ)^a / 2^l
    |argument L p (2^l) i b v (x / s) - argument L p (2^l) i b v (y / s)| ≤
      2 / (2:ℝ)^l + 2 / (2:ℝ)^a * w := by
  intro s
  have he : (2:ℕ)^l * s = 2^a := Nat.mul_div_cancel' (Nat.pow_dvd_pow _ hl)
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (Nat.two_pow_pos a).ne he
  have hw' := (floors x y s hs).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right hw (Nat.cast_nonneg _)))
  unfold argument
  cases p.val b
  · rw [sub_self,abs_zero]
    have := (abs_nonneg _).trans hw
    positivity
  apply (clip_dist _ _).trans
  rw [← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (step_nonneg _ _ _)]
  have he' : (2:ℝ)^l * s = 2^a := by exact_mod_cast he
  have hh : |(if b then (↑(x/s):ℝ) - v else (v:ℝ) - ↑(x/s)) -
      (if b then (↑(y/s):ℝ) - v else (v:ℝ) - ↑(y/s))| =
      |(↑(x/s):ℝ) - ↑(y/s)| := by
    cases b <;> simp [abs_sub_comm]
  rw [hh]
  refine (mul_le_mul (step_le _ _ _) hw' (abs_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  rw [← he']
  field_simp

end
end IntervalSums.Upper.NamedKey.GridFit.Target
