/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedNorm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sharp duality for the mixed error ball

We transport Hölder duality along the diagonal weight factors in the interior
of the exponent range. At the endpoints an extremizer is a single spike or a
constant. A signed lift then gives the exact maximum over the score ball,
even with zero coefficients, empty fibers and a radius of zero.
-/
namespace IntervalSums.Mixed
open Finset
noncomputable section
open Classical

variable {I D : Type} [Fintype I] [Nonempty I] [Fintype D]
    (query : D → I) {μ : I → ℝ}

section Scaling
omit [Nonempty I]

def scale (μ : I → ℝ) (p : ℝ) (x : I → ℝ) (i : I) := μ i ^ (1 / p) * x i

omit [Fintype I] in
theorem scale_nonneg (hμ : ∀ i, 0 < μ i) (p : ℝ) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (i : I) :
    0 ≤ scale μ p x i := mul_nonneg (Real.rpow_nonneg (hμ i).le _) (hx i)

theorem scale_sum (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 0 < p) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) : (∑ i, scale μ p x i ^ p) = ∑ i, μ i * x i ^ p := by
  apply sum_congr rfl
  intro i _
  rw [scale, Real.mul_rpow (Real.rpow_nonneg (hμ i).le _) (hx i), one_div,
    Real.rpow_inv_rpow (hμ i).le hp.ne']

theorem scale_dot (hμ : ∀ i, 0 < μ i) {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : I → ℝ) :
    (∑ i, scale μ q y i * scale μ p x i) = ∑ i, μ i * y i * x i := by
  apply sum_congr rfl
  intro i _
  rw [scale, scale, mul_mul_mul_comm, ← Real.rpow_add (hμ i), one_div, one_div,
    hpq.symm.inv_add_inv_eq_one, Real.rpow_one, mul_assoc]

end Scaling

theorem weighted_holder (hμ : ∀ i, 0 < μ i) (p : Exponent) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, μ i * y i * x i) ≤ outer μ p.conj y * outer μ p x := by
  cases p with
  | one =>
    rw [Exponent.conj, outer, outer, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm (maxOf y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (at_le_max y i) (hμ i).le) (hx i)
  | infty =>
    rw [Exponent.conj, outer, outer, sum_mul]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (at_le_max x i) (mul_nonneg (hμ i).le (hy i))
  | finite p hp =>
    have hpq := Real.HolderConjugate.conjExponent hp
    have H := Real.inner_le_Lp_mul_Lq_of_nonneg univ
      (f := scale μ p.conjExponent y) (g := scale μ p x) hpq.symm
      (fun i _ => scale_nonneg hμ _ hy i) (fun i _ => scale_nonneg hμ _ hx i)
    rw [scale_sum hμ hpq.symm.pos hy, scale_sum hμ hpq.pos hx, scale_dot hμ hpq] at H
    exact H

theorem dot_le (hμ : ∀ i, 0 < μ i) (p : Exponent) (w z : D → ℝ) :
    |∑ d, w d * z d| ≤ dual query μ p w * primal query μ p z := by
  calc
    _ ≤ ∑ d, |w d * z d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d, |w d| * delta query z (query d) := by
      exact sum_le_sum fun d _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_delta query z d) (abs_nonneg _)
    _ = ∑ i, μ i * density query μ w i * delta query z i := by
      simp only [group, weighted_density query hμ]
    _ ≤ _ := weighted_holder hμ p (delta_nonneg query z) (density_nonneg query hμ w)

theorem dot_le_of_primal_le (hμ : ∀ i, 0 < μ i) (p : Exponent) (w : D → ℝ)
    {z : D → ℝ} {ε : ℝ} (hz : primal query μ p z ≤ ε) :
    |∑ d, w d * z d| ≤ ε * dual query μ p w := by
  rw [mul_comm]
  exact (dot_le query hμ p w z).trans (mul_le_mul_of_nonneg_left hz (dual_nonneg query hμ p w))

theorem outer_attained (hμ : ∀ i, 0 < μ i) (p : Exponent) {y : I → ℝ}
    (hy : ∀ i, 0 ≤ y i) : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ outer μ p x ≤ 1 ∧
      (∑ i, μ i * y i * x i) = outer μ p.conj y := by
  cases p with
  | one =>
    obtain ⟨j,hj⟩ := max_attained y
    refine ⟨fun i => if i = j then (μ i)⁻¹ else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact inv_nonneg.mpr (hμ i).le
      · exact le_rfl
    · simp [outer, mul_ite, (hμ j).ne']
    · simp [Exponent.conj, outer, mul_ite, ← hj, mul_right_comm (μ j) (y j), (hμ j).ne']
  | infty =>
    exact ⟨fun _ => 1, fun _ => zero_le_one, max_le _ (fun _ => le_rfl), by simp [Exponent.conj, outer]⟩
  | finite p hp =>
    have hpq := Real.HolderConjugate.conjExponent hp
    let f : I → NNReal := fun i => ⟨scale μ p.conjExponent y i, scale_nonneg hμ _ hy i⟩
    obtain ⟨g, hg, hfg⟩ := (NNReal.isGreatest_Lp univ f hpq.symm).1
    have hg' := NNReal.coe_le_coe.mpr (show ∑ i, g i ^ p ≤ 1 from hg)
    have hfg' := congrArg (fun t : NNReal => (t : ℝ)) hfg
    dsimp only [f] at hfg'
    push_cast at hg' hfg'
    let x := fun i => (g i : ℝ) / μ i ^ (1 / p)
    have hx : ∀ i, 0 ≤ x i := fun i =>
      div_nonneg (g i).property (Real.rpow_nonneg (hμ i).le _)
    have he : scale μ p x = fun i => (g i : ℝ) := by
      ext i
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hμ i) _).ne'
    refine ⟨x, hx, ?_, ?_⟩
    · rw [outer, ← scale_sum hμ hpq.pos hx, he]
      exact Real.rpow_le_one
        (sum_nonneg fun i _ => Real.rpow_nonneg (g i).property _) hg' (one_div_pos.mpr hpq.pos).le
    · rw [← scale_dot hμ hpq, he, Exponent.conj, outer, ← scale_sum hμ hpq.symm.pos hy]
      exact hfg'

/-- Lift an outer error vector to the score addresses with signs chosen by the objective. -/
theorem signed_lift (hμ : ∀ i, 0 < μ i) (p : Exponent) (w : D → ℝ)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ z, primal query μ p z ≤ outer μ p x ∧
      (∑ d, w d * z d) = ∑ i, μ i * density query μ w i * x i := by
  let z := fun d => if 0 ≤ w d then x (query d) else -x (query d)
  refine ⟨z, outer_mono hμ p (delta_nonneg query z) ?_, ?_⟩
  · intro i
    apply delta_le query (hx i)
    intro d hd
    simp [z, hd, apply_ite abs, abs_of_nonneg (hx i)]
  · simp only [weighted_density query hμ, ← group]
    apply sum_congr rfl
    intro d _
    unfold z
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (lt_of_not_ge ‹_›), mul_neg, neg_mul]

/-- The formula for the dual norm is exact at every nonnegative radius. -/
theorem dual_exact (hμ : ∀ i, 0 < μ i) (p : Exponent) (w : D → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun z : D → ℝ => ∑ d, w d * z d) '' {z | primal query μ p z ≤ ε})
      (ε * dual query μ p w) := by
  constructor
  · obtain ⟨x, hx, hnorm, he⟩ := outer_attained hμ p (density_nonneg query hμ w)
    obtain ⟨z, hz, hw⟩ := signed_lift query hμ p w
      (x := fun i => ε * x i) (fun i => mul_nonneg hε (hx i))
    refine ⟨z, ?_, ?_⟩
    · rw [outer_mul hμ p hε hx] at hz
      exact hz.trans (mul_le_of_le_one_right hε hnorm)
    · dsimp only
      rw [hw, dual, ← he, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rintro _ ⟨z, hz, rfl⟩
    exact (le_abs_self _).trans (dot_le_of_primal_le query hμ p w hz)

theorem dual_one (w : D → ℝ) :
    dual query μ .one w = maxOf (fun i => alpha query w i / μ i) := rfl

theorem dual_two (hμ : ∀ i, 0 < μ i) (w : D → ℝ) :
    dual query μ (.finite 2 (by norm_num)) w =
      (∑ i, alpha query w i ^ 2 / μ i) ^ (1 / (2 : ℝ)) := by
  have he : Real.conjExponent 2 = 2 := by norm_num [Real.conjExponent]
  simp only [dual, Exponent.conj, outer, he, density, Real.rpow_two]
  congr 1
  apply sum_congr rfl
  intro i _
  have := (hμ i).ne'
  field_simp

theorem dual_one_le_one (hμ : ∀ i, 0 < μ i) {w : D → ℝ}
    (hw : ∀ i, alpha query w i ≤ μ i) : dual query μ .one w ≤ 1 :=
  max_le _ (fun i => (div_le_one (hμ i)).mpr (hw i))

end
end IntervalSums.Mixed
