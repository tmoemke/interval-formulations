/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SampledSource
public import IntervalSums.SamplingCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted comparison loss with one observed seed per sample

A seed may be correlated with the sampled subdivision. A fresh uniform
seed must give the same joint tests for each individual leaf and its
raw number. No independence of the whole subdivision is assumed.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band Flow
noncomputable section

set_option synthInstance.maxSize 4096

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J I : Type} [Fintype J] [Fintype I] {z : J → ℕ → ℝ} {g : J → ℝ}
    (W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c)
    (hz : ∀ j, Monotone (z j)) (α r : I → ℝ)
    (μ : J → ℝ) (s : J → Seed U hU) (hp : ∀ j, 0 ≤ μ j)

include hp in
theorem weighted_charge (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (hm : ∀ i (F : LeafName (perfect a).size D f → Number d → Seed U hU → ℝ),
      (∑ j, μ j * F ((W j).leaf (hz j) i) ((W j).value (hz j) i) (s j)) =
        ∑ j, μ j * (Law.uniform _).avg (F ((W j).leaf (hz j) i) ((W j).value (hz j) i))) :
    (∑ j, μ j * ∑ i, mismatch α r ((W j).positions i) (answer W hz α r j (s j) i)) ≤
      2 * (∑ j, μ j) * Grid.total α := by
  let σ (j : J) (t : Seed U hU) := if s j = t then μ j else 0
  have hp' (j t) : 0 ≤ σ j t := by unfold σ; split <;> [exact hp _; exact le_rfl]
  have mass (l : LeafName (perfect a).size D f) (i : Fin (perfect a).size)
      (t : Seed U hU) (y : Number d) :
      sampledMass W hz σ l i t y =
      ∑ j, μ j * (if (W j).leaf (hz j) i = l ∧ (W j).value (hz j) i = y then
        (Fintype.card (Seed U hU) : ℝ)⁻¹ else 0) := by
    let F (u : LeafName (perfect a).size D f) (v : Number d) (w : Seed U hU) : ℝ :=
      if u = l ∧ v = y then if w = t then 1 else 0 else 0
    refine Eq.trans ?_ ((hm i F).trans ?_)
    · rw [sampledMass,sum_filter]
      refine sum_congr rfl fun j _ => ?_
      simp only [σ,F,mul_ite,mul_one,mul_zero]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : (W j).leaf (hz j) i = l ∧ (W j).value (hz j) i = y <;>
      simp only [Law.uniform_avg,F,h,if_false] <;> simp
  have bound (t₀ : Seed U hU) := sampled_charge W hz α r σ hp' t₀ hd hn
    (fun l i t y => (mass l i t y).trans (mass l i t₀ y).symm)
  have he (f : J → Seed U hU → ℝ) :
      (∑ t, ∑ j, σ j t * f j t) = ∑ j, μ j * f j (s j) := by
    rw [sum_comm]
    simp [σ,ite_mul]
  have ht : (∑ t, ∑ j, σ j t) = ∑ j, μ j := by
    simpa using he (fun _ _ => 1)
  have h := sum_le_sum (s := univ) (fun t _ => bound t)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,← mul_sum,ht] at h
  have hcard : 0 < (Fintype.card (Seed U hU) : ℝ) := by positivity
  exact (he (fun j t => ∑ i, mismatch α r ((W j).positions i)
    (answer W hz α r j t i))).symm.trans_le (le_of_mul_le_mul_left h hcard)

end
end IntervalSums.Anchor.Subdivision.Witness
