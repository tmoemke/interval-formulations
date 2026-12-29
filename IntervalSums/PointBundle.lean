/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointBundle
public import IntervalSums.PointLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a deterministic family with different source types
-/
namespace IntervalSums.Labels.Multi.Experiment.Deterministic
open Classical Finset Joint
noncomputable section

theorem at_value {P C : Type} {R : Experiment P C} {v : C → ℝ} {x : P → ℝ} {t : ℝ}
    (d : R.Deterministic v t x) (g : R.Good v) {K : Finset P} (hk : R.allows K)
    (z : R.Ω K) (hp : v (R.code K z) * R.factor K z ≠ 0) (p : P) (h : p ∈ K) :
    R.value K z p = x p := by
  let f (y : P → ℝ) : ℝ := if y p = x p then 0 else 1
  have he : R.mean v K f = 0 := (d K hk f (fun y w hy => by simp [f,hy p h])).trans
    (by simp [f])
  have hn := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun z => v (R.code K z) * R.factor K z * f (R.value K z))
    (fun z _ => mul_nonneg (mul_nonneg (g.nonneg _) (R.pos _ _))
      (show 0 ≤ f _ from ite_nonneg le_rfl zero_le_one))).mp he z (mem_univ _)
  by_contra hne
  exact hp (by simpa [f,hne] using hn)

variable {I : Type} [Fintype I] {C P : I → Type} {R : ∀ i, Experiment (P i) (C i)}
    {v : ∀ i, C i → ℝ} {x : ∀ i, P i → ℝ} {t : I → ℝ}

theorem bundle (d : ∀ i, (R i).Deterministic (v i) (t i) (x i))
    (g : ∀ i, (R i).Good (v i)) :
    (bundleRead R).Deterministic (fun c => ∏ i, v i (c i)) (∏ i, t i) (Sigma.uncurry x) := by
  intro K hk f hf
  have he : (bundleRead R).mean (fun c => ∏ i, v i (c i)) K (fun _ => 1) = ∏ i, t i := by
    have h := bundleRead_prod R v K (fun _ _ => 1)
    simp only [prod_const_one] at h
    rw [h]
    exact prod_congr rfl fun i _ => ((d i) _ (hk i) _ (fun _ _ _ => rfl)).trans (mul_one _)
  rw [← he,mean,mean,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_one]
  by_cases hn : (∏ i, v i ((R i).code (fiber K i) (z i))) *
      (∏ i, (R i).factor (fiber K i) (z i)) = 0
  · simp only [bundleRead,hn,zero_mul]
  rw [← prod_mul_distrib] at hn
  congr 1
  apply hf
  rintro ⟨i,p⟩ hp
  exact (d i).at_value (g i) (hk i) (z i)
    (fun h => hn (prod_eq_zero (mem_univ i) h)) p (mem_fiber.mpr hp)

end
end IntervalSums.Labels.Multi.Experiment.Deterministic
