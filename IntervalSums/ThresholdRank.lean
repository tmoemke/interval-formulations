/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ThresholdAverage
public import IntervalSums.Lower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The threshold lifting lemma

Test every rank-one summand on the product of shared-prefix experiments.
Scaling the two factors reciprocally avoids normalizing the input matrix.
-/
namespace IntervalSums.Lower
open Flow Finset Classical
noncomputable section

namespace Prefix
variable {m M A k H : ℕ} {θ U : ℝ} {I : Type} [Fintype I]

theorem rescale {R C : Type} [Fintype R] [Nonempty R]
    (h : R → ℝ) (g : C → ℝ) (hh : ∀ r, 0 ≤ h r) (hg : ∀ w, 0 ≤ g w)
    (hu : 0 ≤ U) (hub : ∀ r w, h r * g w ≤ U) :
    ∃ h' : R → ℝ, ∃ g' : C → ℝ, (∀ r, h' r ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ w, g' w ∈ Set.Icc (0:ℝ) U) ∧ ∀ r w, h r * g w = h' r * g' w := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ h univ_nonempty
  rcases (hh r).eq_or_lt with he|hp
  · have hz (s) := le_antisymm ((hr s (mem_univ _)).trans_eq he.symm) (hh s)
    exact ⟨fun _ => 0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => ⟨le_rfl,hu⟩,
      by simp [hz]⟩
  refine ⟨fun s => h s / h r,fun w => h r * g w,fun s => ⟨div_nonneg (hh s) hp.le,
    (div_le_one hp).mpr (hr s (mem_univ _))⟩,fun w => ⟨mul_nonneg hp.le (hg w),hub r w⟩,?_⟩
  intros
  field_simp

variable (S : Scheme A θ) (φ : Bits m → ℝ)

def average (F : Test m A → Col m A → ℝ) :=
  ∑ z, φ z * (joint S z).avg (fun p => F p.1 p.2)

theorem rectangle [Nonempty (Test m A)] (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hφ : ∀ z, |φ z| ≤ 1) (hp : PositiveTo φ k) (hu : 0 ≤ U)
    (h : Test m A → ℝ) (g : Col m A → ℝ)
    (hh : ∀ r, 0 ≤ h r) (hg : ∀ w, 0 ≤ g w) (hub : ∀ r w, h r * g w ≤ U) :
    -(6^m * θ^k * U) ≤ average S φ (fun r w => h r * g w) := by
  obtain ⟨a,b,ha,hb,he⟩ := rescale h g hh hg hu hub
  let L : Law PUnit.{2} := Law.pure PUnit.unit
  have hn : L.Normal := by simp [Law.Normal,L]
  have hE : energy S L (fun _ => b) ≤ U^2 := by
    simp only [energy,L,Law.pure_avg]
    apply (Law.avg_mono _ (g := fun _ => U^2) fun i _ =>
      pow_le_pow_left₀ (hb _).1 (hb _).2 2).trans_eq
    exact Law.avg_const _ (columns_normal S m) _
  have hx := signed_lower S L ht ht' φ hφ zero_le_one
    (k := k) (fun σ hσ => hp σ hσ.le) hn (fun _ => a) (fun _ => b)
    (fun _ => ha) (fun _ w => (hb w).1) hu hE
  simpa only [average,he,signed,rect,L,Law.pure_avg,one_mul] using hx

theorem sum_factors [Nonempty (Test m A)] (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hφ : ∀ z, |φ z| ≤ 1) (hp : PositiveTo φ k) (hu : 0 ≤ U)
    {F : Test m A → Col m A → ℝ} (hub : ∀ r w, F r w ≤ U) (D : Factors I F) :
    -(Fintype.card I * (6^m * θ^k * U)) ≤ average S φ F := by
  have h i := rectangle S φ ht ht' hφ hp hu (fun r => D.left r i) (D.right i)
    (fun r => D.lpos r i) (D.rpos i) fun r w => by
      apply le_trans _ (hub r w)
      rw [D.eval]
      exact single_le_sum (f := fun j => D.left r j * D.right j w)
        (fun j _ => mul_nonneg (D.lpos r j) (D.rpos j w)) (mem_univ i)
  have he : average S φ F = ∑ i, average S φ (fun r w => D.left r i * D.right i w) := by
    simp only [average,D.eval,Law.avg,mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun z _ => by rw [sum_comm]
  rw [he]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem average_exact {F : Test m A → Col m A → ℝ} {f : Bits m → ℝ}
    (h : ∀ z p, Matches z p → F p.1 p.2 = f z) :
    average S φ F = ∑ z, φ z * f z := by
  apply sum_congr rfl
  intro z _
  congr 1
  exact ((joint S z).avg_congr (g := fun _ => f z)
    (fun i hi => h z _ (joint_good S z i hi))).trans ((joint S z).avg_const (joint_normal S z) _)

end Prefix

open Prefix
variable {m M k H : ℕ} {U η : ℝ}

/-- Lemma 15 in homogeneous form. Take U = 1 for the normalization
in the manuscript. Only the values of the matrix on matched inputs
are used to test the summands. -/
theorem threshold_lift (hH : 4 ≤ H) (hU : 0 < U)
    (F : Test m (2^H) → Col m (2^H) → ℝ) (hub : ∀ r w, F r w ≤ U)
    (f φ : Bits m → ℝ) (h : ∀ z p, Matches z p → F p.1 p.2 = f z)
    (hφ : ∀ z, |φ z| ≤ 1) (hp : PositiveTo φ k)
    (hneg : ∑ z, φ z * f z ≤ -η) :
    RankAtLeast F (η / U / 6^m * (Real.sqrt H / 2)^k) := by
  obtain ⟨S⟩ := scheme H (by omega)
  have hA : 2 ≤ 2^H := by exact Nat.one_lt_pow (by omega) (by decide)
  letI : Nonempty (Threshold (2^H)) := ⟨⟨0,by omega⟩⟩

  have hr : 2 ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hH
  have hr' : 0 < Real.sqrt H := by linarith
  intro I _ D
  have he := sum_factors S φ (by positivity) ((div_le_one hr').mpr hr) hφ hp hU.le hub D
  rw [average_exact S φ h] at he
  have hb := neg_le_neg_iff.mp (he.trans hneg)
  rw [show Real.sqrt H / 2 = (2 / Real.sqrt H)⁻¹ from by rw [inv_div], inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ hU]
  exact hb.trans_eq (by ring)

/-- Threshold matrix of the parity construction, with the constants
kept explicit for the final choice of the parameters. -/
theorem matrix_lower (hH : 4 ≤ H) (hM : 0 < M) (E : System m M)
    (hub : ∀ z, Cube z → quadratic E z ≤ 9 * M)
    (φ : Bits m → ℝ) (hφ : ∀ z, |φ z| ≤ 1) (hp : PositiveTo φ k)
    (hneg : ∑ z, φ z * quadratic E (fun i => if z i then 1 else 0) = -(M:ℝ)/8) :
    RankAtLeast (matrix (A := 2^H) E) (1/72 / 6^m * (Real.sqrt H / 2)^k) := by
  have hu : (0:ℝ) < M := by positivity
  rw [show (1:ℝ)/72 = ((M:ℝ)/8) / (9*M) from by field_simp; ring]
  apply threshold_lift hH (by positivity) _ (fun r w => hub _ (bits_cube r w))
    (fun z => quadratic E (fun i => if z i then 1 else 0)) φ _ hφ hp
  · rw [hneg,neg_div]
  · intro z p h
    exact congrArg (quadratic E) (funext h)

end
end IntervalSums.Lower
