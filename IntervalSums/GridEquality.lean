/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Route

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Equality of physical grid readers

A reader is observed on all natural cuts. Unbounded input coordinates
determine its mesh. For equal meshes the grid origins are spaced by at
least one cell, so no two distinct origins have the same reader.
-/
namespace IntervalSums.Enumerate
noncomputable section

def reader (T : ℕ → ℝ) (R : ℕ) (g : Option (ℕ × ℕ)) : ℕ → ℕ :=
  match g with
  | none => fun _ => 0
  | some (s,j) => fun v => Grid.cell (j * (2:ℝ)^s) ((2:ℝ)^s / R) (T v)

variable {T : ℕ → ℝ} {R : ℕ} {a b d e : ℝ}

private theorem high_cell (ht : ∀ t : ℕ, (t:ℝ) ≤ T t) (hd : 0 < d) (a K : ℝ) :
    ∃ t, a ≤ T t ∧ K < (Grid.cell a d (T t) : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt K
  obtain ⟨t,hh⟩ := exists_nat_gt (a + k*d)
  have he := hh.le.trans (ht t)
  have hu : k ≤ Grid.cell a d (T t) :=
    Nat.le_floor ((le_div_iff₀ hd).mpr (by linarith))
  exact ⟨t,by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le],
    hk.trans_le (Nat.cast_le.mpr hu)⟩

private theorem cell_gap (ht : ∀ t : ℕ, (t:ℝ) ≤ T t) (hd : 0 < d) (he : 0 < e)
    (h : ∀ t, Grid.cell a d (T t) = Grid.cell b e (T t)) (K : ℝ) :
    ∃ k : ℝ, K < k ∧ k * (e-d) < a + d - b := by
  obtain ⟨t,hb,hk⟩ := high_cell ht he b K
  have hlo := (Grid.cell_bounds hb he).1
  unfold Grid.rounded at hlo
  have hu : (T t - a) < ((Grid.cell a d (T t) : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  rw [h t] at hu
  exact ⟨_,hk,by linarith⟩

private theorem mesh_le (ht : ∀ t : ℕ, (t:ℝ) ≤ T t) (hd : 0 < d) (he : 0 < e)
    (h : ∀ t, Grid.cell a d (T t) = Grid.cell b e (T t)) : e ≤ d := by
  by_contra! hde
  obtain ⟨k,hk,hk'⟩ := cell_gap ht hd he h ((a+d-b)/(e-d))
  exact hk'.not_ge ((div_lt_iff₀ (sub_pos.mpr hde)).mp hk).le

private theorem offset_le {i j : ℕ} {w : ℝ} (ht : ∀ t : ℕ, (t:ℝ) ≤ T t)
    (hR : 0 < R) (hw : 0 < w)
    (h : ∀ t, Grid.cell (i*w) (w/R) (T t) = Grid.cell (j*w) (w/R) (T t)) :
    j ≤ i := by
  have hd : 0 < w / (R:ℝ) := by positivity
  obtain ⟨_,_,hk⟩ := cell_gap ht hd hd h 0
  rw [sub_self,mul_zero] at hk
  by_contra! hij
  have hji : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  linarith [mul_le_mul_of_nonneg_right hji hw.le,div_le_self hw.le hr]

private theorem not_blank (ht : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R) (s i : ℕ) :
    reader T R (some (s,i)) ≠ reader T R none := by
  intro h
  obtain ⟨t,_,hh⟩ := high_cell ht (by positivity : 0 < (2:ℝ)^s / R)
    (i * (2:ℝ)^s) 0
  have he : Grid.cell (i * (2:ℝ)^s) ((2:ℝ)^s / R) (T t) = 0 := congrFun h t
  simp [he] at hh

theorem reader_injective {T : ℕ → ℝ} {R : ℕ}
    (ht : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R) : Function.Injective (reader T R) := by
  rintro (_|⟨s,i⟩) (_|⟨r,j⟩) h
  · rfl
  · exact (not_blank ht hR r j h.symm).elim
  · exact (not_blank ht hR s i h).elim
  have he : ∀ t, Grid.cell (i * (2:ℝ)^s) ((2:ℝ)^s / R) (T t) =
      Grid.cell (j * (2:ℝ)^r) ((2:ℝ)^r / R) (T t) := congrFun h
  have hd : (2:ℝ)^s / R = (2:ℝ)^r / R :=
    le_antisymm (mesh_le ht (by positivity) (by positivity) (fun t => (he t).symm))
      (mesh_le ht (by positivity) (by positivity) he)
  have heq : s = r := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    ((div_left_inj' (by positivity : (R:ℝ) ≠ 0)).mp hd)
  subst r
  have hij := le_antisymm (offset_le ht hR (by positivity) (fun t => (he t).symm))
    (offset_le ht hR (by positivity) he)
  rw [hij]

theorem reader_origin (T : ℕ → ℝ) (R s : ℕ) (u : ℝ) :
    reader T R (some (s,⌊u / (2:ℝ)^s⌋₊)) =
      fun t => Grid.cell (Grid.origin (2^s) u) ((2:ℝ)^s / R) (T t) := rfl

theorem reader_recover (T : ℕ → ℝ) (R s : ℕ) (u : ℝ) (prev : Bool) :
    reader T R (some (s,⌊u / (2:ℝ)^s⌋₊ - (if prev then 1 else 0))) =
      fun t => Grid.cell (Route.recover s u prev) ((2:ℝ)^s / R) (T t) := rfl

end
end IntervalSums.Enumerate
