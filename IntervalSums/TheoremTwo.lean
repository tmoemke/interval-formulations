/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerMain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 2 in the manuscript's notation

The parameter estimates use natural logarithms. We convert the inner and
outer logarithm together so that the absolute constant remains independent
of both the exponent and the length.
-/
namespace IntervalSums.Lower
open Mixed
noncomputable section

def logTwo (x : ℝ) := Real.log x / Real.log 2

def beta (p : Exponent) (n : ℕ) (t : ℝ) :=
  let l := logTwo (1 + n/t)
  match p with
  | .one => min 1 l
  | .finite u _ => min u l
  | .infty => l

theorem change_base (p : Exponent) (n : ℕ) {t : ℝ} (ht : 0 < t) (hn : t ≤ n) :
    logTwo (2 + beta p n t) ≤ 4 * Real.log (2 + depth p n t) := by
  have ht2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hl : 0 < Real.log 2 := by linarith
  have hL : Real.log 2 ≤ Real.log (1 + n/t) :=
    Real.log_le_log (by norm_num) (by linarith [(one_le_div ht).mpr hn])
  have hj : 0 ≤ logTwo (1 + n/t) := div_nonneg (hl.le.trans hL) hl.le
  have hj' : logTwo (1 + n/t) ≤ 2 * Real.log (1 + n/t) := by
    rw [logTwo,div_le_iff₀ hl]
    nlinarith
  have hb : 0 ≤ beta p n t ∧ beta p n t ≤ 2 * depth p n t := by
    cases p with
    | infty => exact ⟨hj,hj'⟩
    | one =>
      simp only [beta,depth]
      constructor
      · exact le_min zero_le_one hj
      · rcases min_choice (1:ℝ) (Real.log (1+n/t)) with e|e <;> rw [e]
        · exact (min_le_left ..).trans (by norm_num)
        · exact (min_le_right ..).trans hj'
    | finite u hu =>
      simp only [beta,depth]
      constructor
      · exact le_min (by linarith) hj
      · rcases min_choice u (Real.log (1+n/t)) with e|e <;> rw [e]
        · exact (min_le_left ..).trans (by linarith)
        · exact (min_le_right ..).trans hj'
  have hd := (depth_properties p n ht).1
  have he : 2 + beta p n t ≤ (2 + depth p n t)^2 := by nlinarith [hb.2]
  have hg := Real.log_le_log (by linarith [hb.1]) he
  rw [Real.log_pow] at hg
  have hv := Real.log_nonneg (show 1 ≤ 2 + depth p n t by linarith)
  rw [logTwo,div_le_iff₀ hl]
  push_cast at hg
  nlinarith

/-- The matching lower bound with one pair of absolute constants for
every real exponent and infinity. Each hard instance uses unrestricted
binary words and at most n equally weighted, integer-scale counts. -/
theorem theorem_two :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → HardInstance p n ε ((2:ℝ) ^ (c * t * logTwo (2 + beta p n t))) := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := threshold_lower
  refine ⟨c/4,t₀,by positivity,ht,?_⟩
  intro p n ε hε t hs
  obtain ⟨m,M,A,E,hA,hn,hne,hD,hi,hL⟩ := hmain p n ε hε hs
  refine ⟨m,M,A,E,hA,hn,hne,hD,hi,?_⟩
  intro V I _ _ _ L h
  apply le_trans _ (hL V I L h)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht' := ht.trans_le hs
  have hb := change_base p n ht' (min_le_left ..)
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c / 4 * t)).trans_eq (by ring)

end
end IntervalSums.Lower
