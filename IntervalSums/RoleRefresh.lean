/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacing one coordinate of a product sample

Expose every other computation before drawing the one whose
selection probabilities we want to measure.
-/
namespace IntervalSums.Flow.Law
open Finset Classical
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {X : R → Type}
    [∀ j, Fintype (X j)] (w : ∀ j, Law (X j)) (a : R)

theorem refresh (hn : (w a).Normal) (g : (∀ j, X j) → ℝ) :
    (together w).avg (fun z => (w a).avg (fun x => g (Function.update z a x))) =
      (together w).avg g := by
  let L := (together w).bind (fun z => (w a).map (fun x => Function.update z a x))
  refine Eq.trans ?_ (eq_together w L ?_ g)
  · simp only [L,bind_avg,map_avg]
  intro f
  let u := fun j (x : X j) => if j = a then (1:ℝ) else f j x
  have he (z : ∀ j, X j) (x : X a) :
      ∏ j, f j (Function.update z a x j) = f a x * ∏ j, u j (z j) := by
    rw [← mul_prod_erase _ _ (mem_univ a),Function.update_self]
    congr 1
    rw [← mul_prod_erase _ (fun j => u j (z j)) (mem_univ a)]
    simp only [u,if_pos rfl,one_mul]
    exact prod_congr rfl fun j hj => by
      have hh := (mem_erase.mp hj).1
      rw [Function.update_of_ne hh,if_neg hh]
  simp only [L,bind_avg,map_avg,he]
  have hx (b : ℝ) : (w a).avg (fun x => f a x * b) = (w a).avg (f a) * b := by
    simp [avg,sum_mul,mul_assoc]
  simp_rw [hx]
  rw [avg_scale,together_prod]
  rw [← mul_prod_erase _ (fun j => (w j).avg (f j)) (mem_univ a)]
  congr 1
  rw [← mul_prod_erase _ (fun j => (w j).avg (u j)) (mem_univ a)]
  simp only [u,if_true,avg_const _ hn,one_mul]
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

end
end IntervalSums.Flow.Law
