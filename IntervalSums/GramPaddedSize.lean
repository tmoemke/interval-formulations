/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateFrame
public import IntervalSums.UniformKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the optional physical rows

Each occurrence adds a single presence bit. The remaining information
uses the original physical row bound, independently in each layer.
-/
namespace IntervalSums.Signed.Gram
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M N e u : ℕ} {Q : ℝ} {Y K : Type}

theorem LayerPlan.count_real (p : LayerPlan n m M) :
    (Nat.card p.Column : ℝ) ≤
      (2:ℝ)^(1000*2^m : ℝ) * Nat.card ((family m).PhysicalRows M p.headers) := by
  letI : Finite ((family m).PhysicalRows M p.headers) := (family m).physical_finite _ _
  apply ((Nat.cast_le (α := ℝ)).mpr (Nat.card_le_card_of_injective p.store p.store_inj)).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Source m),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact_mod_cast source_count m

theorem FramePlan.count_real (p : FramePlan n m M e) {B : ℝ}
    (h : ∀ H, (Nat.card ((family m).PhysicalRows M H) : ℝ) ≤ B) :
    (Nat.card p.Column : ℝ) ≤
      ((Nat.card (PhysicalSeeds m M) : ℝ) * ((2:ℝ)^(1000*2^m : ℝ) * B))^e := by
  letI : ∀ b, ∀ s, Fintype (p s b).Column := fun b s => (p s b).alphabet
  rw [Column,Nat.card_pi,Nat.cast_prod]
  conv_rhs => rw [← Fintype.card_fin e,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro b _
  rw [Nat.card_sigma,Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun s _ =>
    ((p s b).count_real).trans (mul_le_mul_of_nonneg_left (h _) (by positivity)))).trans
  rw [card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem FramePlan.sigma_real [Fintype Y] [Fintype K] (p : Y → K → FramePlan n m M e)
    {B : ℝ} (h : ∀ y w, (Nat.card (p y w).Column : ℝ) ≤ B) :
    (Nat.card (Σ y : Y, Σ w : K, (p y w).Column) : ℝ) ≤
      Nat.card Y * ((Nat.card K : ℝ) * B) := by
  letI : ∀ y w, Fintype (p y w).Column := fun y w => (p y w).alphabet
  rw [Nat.card_sigma,Nat.cast_sum,Nat.card_eq_fintype_card (α := Y),
    Nat.card_eq_fintype_card (α := K)]
  refine (sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (by rw [card_univ,nsmul_eq_mul]))
  intro y _
  rw [Nat.card_sigma,Nat.cast_sum]
  exact (sum_le_card_nsmul _ _ B (fun w _ => h y w)).trans
    (le_of_eq (by rw [card_univ,nsmul_eq_mul]))

theorem dyadic_product {x y a b T : ℝ} (hy : 0 ≤ y)
    (hx : x ≤ (2:ℝ)^(a*T)) (hy' : y ≤ (2:ℝ)^(b*T)) :
    x*y ≤ (2:ℝ)^((a+b)*T) := by
  rw [add_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hx hy' hy (by positivity)

end
end IntervalSums.Signed.Gram
