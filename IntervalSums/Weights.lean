/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Duality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing query weights for a known objective

Delete the queries with zero coefficient mass and restrict to the remaining
score addresses. The objective is unchanged, and the probabilities
proportional to the query masses minimize the dual norm simultaneously
for all exponents.
-/
namespace IntervalSums.Mixed
open Finset
noncomputable section
open Classical

variable {I D : Type} [Fintype I] [Fintype D]
    (query : D → I) (w : D → ℝ)

theorem mass_le_dual [Nonempty I] {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (p : Exponent) : (∑ d, |w d|) ≤ dual query μ p w := by
  have H := weighted_holder hμ p (x := fun _ => 1) (fun _ => zero_le_one)
    (density_nonneg query hμ w)
  simpa only [weighted_density query hμ, mul_one, sum_alpha,
    outer_const hs p zero_le_one, dual] using H

abbrev ActiveQuery := {i : I // 0 < alpha query w i}
abbrev ActiveAddress := {d : D // 0 < alpha query w (query d)}

def restrictedQuery (d : ActiveAddress query w) : ActiveQuery query w :=
  ⟨query d.1,d.2⟩

def proportional (i : ActiveQuery query w) := alpha query w i.1 / (∑ d, |w d|)

omit [Fintype I] in
theorem inactive_zero {d : D} (hd : ¬ 0 < alpha query w (query d)) : w d = 0 := by
  have he : alpha query w (query d) = 0 :=
    le_antisymm (le_of_not_gt hd) (alpha_nonneg query w _)
  have ht := (sum_eq_zero_iff_of_nonneg (fun i _ => by
    exact show 0 ≤ (if query i = query d then |w i| else 0) by split <;> simp)).mp he d
    (mem_univ d)
  simpa using ht

omit [Fintype I] in
theorem restricted_dot (z : D → ℝ) :
    (∑ d : ActiveAddress query w, w d.1 * z d.1) = ∑ d, w d * z d := by
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun d => 0 < alpha query w (query d)) (fun d => w d * z d)]
  rw [eq_comm, add_eq_left]
  exact sum_eq_zero fun d _ => by rw [inactive_zero query w d.2, zero_mul]

omit [Fintype I] in
theorem restricted_alpha (i : ActiveQuery query w) :
    alpha (restrictedQuery query w) (fun d => w d.1) i = alpha query w i.1 := by
  unfold alpha
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun d => 0 < alpha query w (query d)) (fun d => if query d = i.1 then |w d| else 0)]
  have he : ∀ d, restrictedQuery query w d = i ↔ query d.1 = i.1 :=
    fun d => Subtype.ext_iff
  simp only [he]
  rw [eq_comm, add_eq_left]
  exact sum_eq_zero fun d _ => by simp [inactive_zero query w d.2]

theorem active_mass :
    (∑ i : ActiveQuery query w, alpha query w i.1) = ∑ d, |w d| := by
  rw [← sum_alpha query, ← Fintype.sum_subtype_add_sum_subtype
    (fun i => 0 < alpha query w i) (alpha query w), eq_comm, add_eq_left]
  exact sum_eq_zero fun i _ =>
    le_antisymm (le_of_not_gt i.2) (alpha_nonneg query w _)

theorem active_nonempty (hw : 0 < ∑ d, |w d|) : Nonempty (ActiveQuery query w) := by
  by_contra hn
  haveI : IsEmpty (ActiveQuery query w) := not_nonempty_iff.mp hn
  rw [← active_mass query w, sum_of_isEmpty] at hw
  exact lt_irrefl _ hw

theorem proportional_weights (hw : 0 < ∑ d, |w d|) :
    (∀ i, 0 < proportional query w i) ∧ (∑ i, proportional query w i) = 1 := by
  exact ⟨fun i => div_pos i.2 hw, by
    rw [show proportional query w = (fun i => alpha query w i.1 / ∑ d, |w d|) from rfl,
      ← sum_div, active_mass, div_self hw.ne']⟩

theorem proportional_dual (hw : 0 < ∑ d, |w d|) (p : Exponent) :
    letI := active_nonempty query w hw
    dual (restrictedQuery query w) (proportional query w) p (fun d => w d.1) =
      ∑ d, |w d| := by
  letI := active_nonempty query w hw
  have hd : density (restrictedQuery query w) (proportional query w) (fun d => w d.1) =
      (fun _ => ∑ d, |w d|) := by
    ext i
    rw [density, restricted_alpha, proportional, div_div_cancel₀ i.2.ne']
  rw [dual, hd, outer_const (proportional_weights query w hw).2 p.conj hw.le]

end
end IntervalSums.Mixed
