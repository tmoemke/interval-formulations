/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the rounded thresholds of Theorem 7 with integers

The price w i is already rounded to an integer. In units of 1/(k * 2^h)
the decayed start masses and the grid steps are integers at every level.
Here 1/k is the precision λ. This relates the actual integer comparisons
to the real-valued price bound and the differences used to encode a rank.
-/

namespace IntervalSums.CutMass
open Finset CutCounters CutCharge

variable {I : Type} [Fintype I]

def scale (k h : ℕ) := k * 2 ^ h

def total (w lev start : I → ℕ) (k h t x : ℕ) : ℕ :=
  ∑ i, if start i ≤ x then k * w i * 2 ^ (h - ((t - lev i) + (lev i - t))) else 0

def gap (w lev start : I → ℕ) (k h t v j : ℕ) :=
  total w lev start k h t j - total w lev start k h t v

def threshold (w lev start : I → ℕ) (k h t v j : ℕ) :=
  roundUp (grid k (2 ^ h) (gap w lev start k h t v j)) (total w lev start k h t v)

variable {w lev start : I → ℕ} {k h t v j : ℕ}

theorem scale_pos (hk : 0 < k) (h : ℕ) : 0 < scale k h :=
  Nat.mul_pos hk (Nat.pow_pos (by decide))

theorem total_mono (w lev start : I → ℕ) (k h t : ℕ) :
    Nondecreasing (total w lev start k h t) := by
  intro x y hxy
  unfold total
  refine sum_le_sum fun i _ => ?_
  by_cases hx : start i ≤ x
  · rw [if_pos hx, if_pos (hx.trans hxy)]
  · rw [if_neg hx]
    exact Nat.zero_le _

theorem threshold_mono (w lev start : I → ℕ) (k h t v : ℕ) :
    Nondecreasing (threshold w lev start k h t v) :=
  grid_threshold_mono k (Nat.pow_pos (by decide))
    (fun _ _ hle => Nat.sub_le_sub_right (total_mono w lev start k h t hle) _) _

theorem total_real (w start : I → ℕ) (k : ℕ)
    (hl : ∀ i, lev i ≤ h) (ht : t ≤ h) (x : ℕ) :
    (total w lev start k h t x : ℝ) =
      (scale k h : ℝ) * CutCharge.mass (fun i => (w i : ℝ)) lev start t x := by
  rw [total, Nat.cast_sum, CutCharge.mass, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · have hi := hl i
    have le : t - lev i + (lev i - t) ≤ h := by omega
    simp only [scale, decay, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    rw [← div_eq_mul_inv, ← mul_div_assoc, eq_div_iff (by positivity)]
    conv_lhs => rw [mul_assoc, ← pow_add, Nat.sub_add_cancel le]
    ring
  · simp

theorem gap_real (w start : I → ℕ) (k : ℕ) (hl : ∀ i, lev i ≤ h)
    (ht : t ≤ h) (hv : v ≤ j) :
    (gap w lev start k h t v j : ℝ) = (scale k h : ℝ) *
      (CutCharge.mass (fun i => (w i : ℝ)) lev start t j - CutCharge.mass (fun i => (w i : ℝ)) lev start t v) := by
  rw [gap, Nat.cast_sub (total_mono _ _ _ _ _ _ hv), total_real w start k hl ht,
    total_real w start k hl ht, mul_sub]

/-- At the next level the q-th last event may move to the left or disappear. -/
theorem gap_adjacent (w start : I → ℕ) (k : ℕ) (hl : ∀ i, lev i ≤ h)
    (ht : t+1 ≤ h) {v' : ℕ} (hm : v' ≤ v) (hv : v ≤ j) :
    gap w lev start k h t v j ≤ gap w lev start k h (t+1) v' j * 2 := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [gap_real w start k hl (by omega) hv, Nat.cast_mul, Nat.cast_ofNat,
      gap_real w start k hl ht (hm.trans hv), mul_assoc, mul_comm _ (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
      (gap_next (w := fun i => (w i : ℝ)) (fun _ => by positivity) lev start t hm hv)
      (Nat.cast_nonneg _)

theorem total_le (w lev start : I → ℕ) (k h t j : ℕ) :
    total w lev start k h t j ≤ (∑ i, w i) * scale k h := by
  rw [total, sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · calc
      _ ≤ k * w i * 2 ^ h := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
      _ = _ := by rw [scale, Nat.mul_comm k (w i), Nat.mul_assoc]
  · exact Nat.zero_le _

theorem rank_le (hk : 0 < k) {m : ℕ} (hw : ∑ i, w i ≤ 2*m) (ht : t ≤ h) :
    level (scale k h) (gap w lev start k h t v j) + t ≤ (max 1 (2*m)).log2 + h := by
  have ha : gap w lev start k h t v j ≤ 2*m * scale k h :=
    (Nat.sub_le ..).trans ((total_le w lev start k h t j).trans (Nat.mul_le_mul_right _ hw))
  have hd := (Nat.div_lt_iff_lt_mul (scale_pos hk h)).mpr
    (show gap w lev start k h t v j < (2*m + 1) * scale k h by
      rw [Nat.add_mul, Nat.one_mul]
      have := scale_pos hk h
      omega)
  apply Nat.add_le_add _ ht
  exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega :
    max 1 (gap w lev start k h t v j / scale k h) ≠ 0)).trans (by omega))


/-- The decoder recovers the rounded integer threshold from the offset,
the level and the total mass through j. -/
theorem threshold_decode (w lev start : I → ℕ) (k h t : ℕ) (hv : v ≤ j) :
    let s := grid k (2 ^ h) (gap w lev start k h t v j)
    let M := total w lev start k h t j
    let x := total w lev start k h t v
    (M/s + 1 - offset s x M) * s = threshold w lev start k h t v j := by
  exact offset_decode (grid_pos k (by positivity : 0 < (2 : ℕ) ^ h) (gap w lev start k h t v j)) (total_mono _ _ _ _ _ _ hv)

/-- Before level t's first unit of mass there is no rounding loss to bound
for an incorrectly included start of that level. -/
theorem threshold_error (w start : I → ℕ) (hk : 0 < k) (hl : ∀ i, lev i ≤ h)
    (ht : t ≤ h) (hv : v ≤ j)
    (hg : 1 ≤ CutCharge.mass (fun i => (w i : ℝ)) lev start t j -
      CutCharge.mass (fun i => (w i : ℝ)) lev start t v) :
    (threshold w lev start k h t v j : ℝ) / scale k h -
      CutCharge.mass (fun i => (w i : ℝ)) lev start t v ≤
      (1 / (k : ℝ)) * (CutCharge.mass (fun i => (w i : ℝ)) lev start t j -
        CutCharge.mass (fun i => (w i : ℝ)) lev start t v) := by
  have ps : 0 < (scale k h : ℝ) := by exact_mod_cast scale_pos hk h
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : scale k h ≤ gap w lev start k h t v j := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [gap_real w start k hl ht hv]
    exact le_mul_of_one_le_right ps.le hg
  have ge := grid_error hk (Nat.pow_pos (by decide) : 0 < (2 : ℕ) ^ h) hm
    (total w lev start k h t v)
  have he : ((threshold w lev start k h t v j : ℝ) -
      total w lev start k h t v) * k ≤ (gap w lev start k h t v j : ℝ) := by
    have hu : total w lev start k h t v ≤ threshold w lev start k h t v j :=
      (roundUp_bounds (grid_pos k (by positivity : 0 < (2 : ℕ) ^ h) (gap w lev start k h t v j)) _).1
    rw [← Nat.cast_sub hu, ← Nat.cast_mul]
    exact_mod_cast ge
  rw [gap_real w start k hl ht hv, total_real w start k hl ht v] at he
  rw [one_div, inv_mul_eq_div, le_div_iff₀ pk, div_sub' ps.ne',
    div_mul_eq_mul_div, div_le_iff₀ ps, mul_comm _ (scale k h : ℝ)]
  exact he

/-- It suffices to check integer comparisons at any active cut in the
lifetime. Every price estimate at the last cut then follows automatically. -/
theorem bounds_of_integer_tests [DecidableEq I] (D : Direction I)
    (hw : ∀ i, 1 ≤ w i) (hk : 0 < k) (hl : ∀ i, lev i ≤ h)
    {K : ℕ} (f : I → ℕ) (cap : ℕ → ℕ) (hcap : ∀ t ≤ h, cap t ≤ K)
    (hlast : ∀ t ≤ h, ∀ v ∈ D.events t, v ≤ D.lastCut t v)
    (hlife : ∀ t ≤ h, ∀ v ∈ D.events t,
      ((D.events t).filter fun z => v < z ∧ z ≤ D.lastCut t v).card < cap t)
    (hi : ∀ t ≤ h, ∀ v ∈ D.events t, ∀ i ∈ D.extra t v,
      lev i = t ∧ v < D.start i ∧ ∃ x, D.start i ≤ x ∧ x ≤ D.lastCut t v ∧
        total w lev D.start k h t (D.start i) ≤ threshold w lev D.start k h t v x)
    (htests : ∀ i, f i ≤ 2 * D.incidences h i) :
    D.Bounds (fun i => (w i : ℝ)) lev h K (1 / (k : ℝ)) f := by
  have ps : 0 < (scale k h : ℝ) := by exact_mod_cast scale_pos hk h
  apply D.bounds_of_thresholds (fun i => by exact_mod_cast hw i) (by positivity)
    cap (fun t v => (threshold w lev D.start k h t v (D.lastCut t v) : ℝ) /
      scale k h) hcap hlast hlife _ _ htests
  · intro t ht v hv i hi'
    obtain ⟨he,hv',x,hx,hx',hi''⟩ := hi t ht v hv i hi'
    refine ⟨he,hv',hx.trans hx',?_⟩
    rw [le_div_iff₀ ps, mul_comm, ← total_real w D.start k hl ht]
    exact_mod_cast hi''.trans (threshold_mono _ _ _ _ _ _ _ hx')
  · intro t ht v hv
    exact threshold_error w D.start hk hl ht (hlast t ht v hv)

end IntervalSums.CutMass
