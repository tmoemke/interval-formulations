/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSymmetrization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The absolute finite-class Rademacher bound

The number of different evaluation vectors can be much smaller than the
number of continuations. We pay only for those vectors, allowing the
continuation to be chosen after all signs are known.
-/
namespace IntervalSums.Flow
open Finset Real
noncomputable section
open Classical

theorem Law.avg_exp {X : Type} (L : Law X) (hn : L.Normal) (f : X → ℝ) :
    exp (L.avg f) ≤ L.avg (fun x => exp (f x)) := by
  have hw : ∑ i, L.weight i = 1 := by simpa [Normal, avg] using hn
  exact convexOn_exp.map_sum_le (fun i _ => L.nonneg i) hw
    (p := fun i => f (L.draw i)) (fun _ _ => Set.mem_univ _)

theorem Law.avg_finset_sum {X J : Type} (L : Law X) (s : Finset J) (f : J → X → ℝ) :
    L.avg (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, L.avg (f j) := by
  simp only [avg, mul_sum]
  exact sum_comm

namespace Sample
variable {X G I : Type} [Fintype I] [DecidableEq I]

def dotSign (x : I → ℝ) (σ : I → Bool) := ∑ i, sign (σ i) * x i

theorem exp_dotSign (x : I → ℝ) (t : ℝ) :
    (Law.uniform (I → Bool)).avg (fun σ => exp (t * dotSign x σ)) =
      ∏ i, cosh (t * x i) := by
  let f (i : I) (b : Bool) := exp (t * (sign b * x i))
  have he (i : I) : ∑ b, f i b = 2 * cosh (t * x i) := by
    rw [Fintype.sum_bool, cosh_eq]
    simp [f, sign]
    ring
  rw [Law.uniform_avg, Fintype.card_fun, Fintype.card_bool]
  simp only [dotSign, mul_sum _ _ t, exp_sum]
  change _ * (∑ σ : I → Bool, ∏ i, f i (σ i)) = _
  rw [← Fintype.prod_sum f]
  simp only [he, prod_mul_distrib, prod_const, card_univ, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem exp_dotSign_le {x : I → ℝ} {A : ℝ} (hx : ∀ i, |x i| ≤ A) (t : ℝ) :
    (Law.uniform (I → Bool)).avg (fun σ => exp (t * dotSign x σ)) ≤
      exp (Fintype.card I * ((t*A)^2 / 2)) := by
  rw [exp_dotSign, Real.exp_nat_mul, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ =>
    (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
  rw [mul_pow, mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hx i).trans (le_abs_self A))) (sq_nonneg _))
    (by norm_num)

theorem massart_moment {s : Finset (I → ℝ)} {A : ℝ}
    (hs : ∀ x ∈ s, ∀ i, |x i| ≤ A)
    {u : (I → Bool) → (I → ℝ)} (hu : ∀ σ, u σ ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    (Law.uniform (I → Bool)).avg (fun σ => exp (t * |dotSign (u σ) σ|)) ≤
      2 * s.card * exp (Fintype.card I * ((t*A)^2 / 2)) := by
  let g (x : I → ℝ) (σ : I → Bool) :=
    exp (t * dotSign x σ) + exp ((-t) * dotSign x σ)
  let L := Law.uniform (I → Bool)
  have he (σ : I → Bool) : exp (t * |dotSign (u σ) σ|) ≤ ∑ x ∈ s, g x σ := by
    have hg : exp (t * |dotSign (u σ) σ|) ≤ g (u σ) σ := by
      simpa only [abs_mul, abs_of_nonneg ht, g, neg_mul] using exp_abs_le (t * dotSign (u σ) σ)
    exact hg.trans (single_le_sum (f := fun x => g x σ)
      (fun x _ => by unfold g; positivity) (hu σ))
  refine (L.avg_mono (g := fun σ => ∑ x ∈ s, g x σ) (fun _ _ => he _)).trans ?_
  rw [L.avg_finset_sum]
  let b := exp (Fintype.card I * ((t*A)^2 / 2))
  have hx (x) (hx : x ∈ s) : L.avg (g x) ≤ b+b := by
    unfold g
    rw [Law.avg_add]
    refine add_le_add (exp_dotSign_le (hs x hx) t) ?_
    simpa only [neg_mul, neg_sq] using exp_dotSign_le (hs x hx) (-t)
  refine (sum_le_sum hx).trans ?_
  rw [sum_const, nsmul_eq_mul]
  unfold b
  exact le_of_eq (by ring)

private theorem optimize {E A n L : ℝ} (hE : 0 ≤ E) (hA : 0 < A) (hn : 0 < n) (hL : 0 ≤ L)
    (h : ∀ t : ℝ, 0 ≤ t → t*E ≤ L + n*((t*A)^2/2)) :
    n⁻¹ * E ≤ A * √(2 * L / n) := by
  have H := h (E/(n*A^2)) (by positivity)
  field_simp at H
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow A, sq_sqrt (by positivity)]
  field_simp
  nlinarith

theorem massart [Nonempty I] {s : Finset (I → ℝ)} {A : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hs : ∀ x ∈ s, ∀ i, |x i| ≤ A) (hN : s.card ≤ N)
    {u : (I → Bool) → (I → ℝ)} (hu : ∀ σ, u σ ∈ s) :
    (Fintype.card I : ℝ)⁻¹ * (Law.uniform (I → Bool)).avg (fun σ => |dotSign (u σ) σ|) ≤
      A * √(2 * log (2 * N) / Fintype.card I) := by
  rcases hA.eq_or_lt with rfl|ha
  · have he (σ i) : u σ i = 0 := abs_nonpos_iff.mp (hs _ (hu σ) i)
    simp [dotSign, he, Law.avg]
  let L := Law.uniform (I → Bool)
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < N := lt_of_lt_of_le (card_pos.mpr ⟨_,hu (fun _ => false)⟩) hN
  have hp : (1:ℝ) ≤ 2 * N := by exact_mod_cast (show 1 ≤ 2 * N by omega)
  apply optimize (L.avg_nonneg (fun _ _ => abs_nonneg _)) ha hn (log_nonneg hp)
  intro t ht
  apply exp_le_exp.mp
  rw [exp_add, exp_log (zero_lt_one.trans_le hp), ← Law.avg_scale]
  apply le_trans (L.avg_exp (Law.uniform_normal _) _)
  apply (massart_moment hs hu ht).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) (by norm_num)) (exp_pos _).le

def vectors [Fintype G] (F : G → X → ℝ) (z : I → X) : Finset (I → ℝ) :=
  univ.image fun g i => F g (z i)

theorem massart_complexity [Fintype G] [Nonempty I] {F : G → X → ℝ}
    {A : ℝ} {N : ℕ} (hA : 0 ≤ A) (hF : ∀ g x, |F g x| ≤ A)
    (hN : ∀ z : I → X, (vectors F z).card ≤ N) :
    Complexity F I (A * √(2 * log (2 * N) / Fintype.card I)) := by
  intro z choose
  let u := fun σ i => F (choose σ) (z i)
  have hu (σ) : u σ ∈ vectors F z := mem_image.mpr ⟨choose σ,mem_univ _,rfl⟩
  have hs : ∀ x ∈ vectors F z, ∀ i, |x i| ≤ A := by
    intro x hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hx
    exact fun _ => hF _ _
  have he (σ) : |signed F z σ (choose σ)| =
      (Fintype.card I : ℝ)⁻¹ * |dotSign (u σ) σ| := by
    rw [signed, Law.uniform_avg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)]
    rfl
  simp only [he, Law.avg_scale]
  exact massart hA hs (hN z) hu

end Sample
end
end IntervalSums.Flow
