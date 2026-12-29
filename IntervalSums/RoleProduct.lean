/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Independent choices for roles with different sample spaces

A port keeps a subfamily of roles. Each retained role can report a
function of its own draw. Since distinct retained roles use distinct
draws, the entire report has the product law of these local reports.
-/
namespace IntervalSums.Flow.Law
open Finset Classical
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {X : I → Type} (w : ∀ i, Law (X i))

def together : Law (∀ i, X i) :=
  ⟨(i : I) → (w i).Ω, inferInstance, fun z => ∏ i, (w i).weight (z i),
    fun _ => prod_nonneg (fun _ _ => (w _).nonneg _), fun z i => (w i).draw (z i)⟩

theorem together_prod (f : ∀ i, X i → ℝ) :
    (together w).avg (fun z => ∏ i, f i (z i)) = ∏ i, (w i).avg (f i) := by
  let g := fun i x => (w i).weight x * f i ((w i).draw x)
  exact (sum_congr rfl fun z _ => (prod_mul_distrib (f := fun i => (w i).weight (z i))
    (g := fun i => f i ((w i).draw (z i)))).symm).trans (Fintype.prod_sum g).symm

theorem together_normal (h : ∀ i, (w i).Normal) : (together w).Normal := by
  simpa only [Law.Normal, prod_const_one, Law.avg_const _ (h _)] using together_prod w (fun _ _ => 1)

theorem eq_together [∀ i, Fintype (X i)] (L : Law (∀ i, X i))
    (h : ∀ f : ∀ i, X i → ℝ, L.avg (fun z => ∏ i, f i (z i)) = ∏ i, (w i).avg (f i))
    (g : (∀ i, X i) → ℝ) : L.avg g = (together w).avg g := by
  let d (u : ∀ i, X i) (i : I) (x : X i) : ℝ := if x = u i then 1 else 0
  have he (u z : ∀ i, X i) : (∏ i, d u i (z i)) = if z = u then 1 else 0 := by
    by_cases hz : z = u
    · simp [hz,d]
    rw [if_neg hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact prod_eq_zero (mem_univ i) (by simp [d,hi])
  have hg (z : ∀ i, X i) : g z = ∑ u, g u * ∏ i, d u i (z i) := by
    simp [he,mul_ite]
  have H (P : Law (∀ i, X i)) :
      P.avg g = ∑ u, g u * P.avg (fun z => ∏ i, d u i (z i)) := by
    rw [← P.avg_weighted_sum]
    exact P.avg_congr fun _ _ => hg _
  rw [H L,H (together w)]
  exact sum_congr rfl fun u _ => congrArg (g u * ·)
    ((h (d u)).trans (together_prod w (d u)).symm)

variable [Fintype J]

private theorem selected_prod (e : J ↪ I) (f : I → ℝ)
    (h : ∀ i, (∀ j, e j ≠ i) → f i = 1) : ∏ i, f i = ∏ j, f (e j) := by
  rw [← prod_image e.injective.injOn]
  exact (prod_subset (subset_univ _) fun i _ hi => h i fun j he =>
    hi (mem_image.mpr ⟨j,mem_univ _,he⟩)).symm

theorem together_select (e : J ↪ I) (hn : ∀ i, (w i).Normal)
    (f : ∀ j, X (e j) → ℝ) :
    (together w).avg (fun z => ∏ j, f j (z (e j))) = ∏ j, (w (e j)).avg (f j) := by
  let b (i : I) (x : X i) := ∏ j, if h : e j = i then f j (h.symm ▸ x) else 1
  have hb (j : J) : b (e j) = f j := by
    funext x
    unfold b
    rw [prod_eq_single j]
    · simp
    · exact fun k _ hk => dif_neg (fun h => hk (e.injective h))
    · simp
  have he (z : ∀ i, X i) : (∏ j, f j (z (e j))) = ∏ i, b i (z i) := by
    rw [selected_prod e (fun i => b i (z i)) (fun i hi => by simp [b,hi])]
    simp only [hb]
  have hav (i : I) (hi : ∀ j, e j ≠ i) : (w i).avg (b i) = 1 := by
    simp [b,hi,Law.avg_const _ (hn i)]
  simp only [he,together_prod]
  rw [selected_prod e _ hav]
  simp only [hb]

variable [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]

theorem together_restrict (v : ∀ j, Law (Y j)) (e : J ↪ I) (f : ∀ j, X (e j) → Y j)
    (hn : ∀ i, (w i).Normal)
    (hm : ∀ j (g : Y j → ℝ), (w (e j)).avg (fun z => g (f j z)) = (v j).avg g)
    (g : (∀ j, Y j) → ℝ) :
    (together w).avg (fun z => g (fun j => f j (z (e j)))) = (together v).avg g := by
  let r (z : ∀ i, X i) := fun j => f j (z (e j))
  refine eq_together v ((together w).map r) ?_ g
  intro b
  rw [map_avg]
  exact (together_select w e hn (fun j x => b j (f j x))).trans
    (prod_congr rfl fun j _ => hm j (b j))

end
end IntervalSums.Flow.Law
