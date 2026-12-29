/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compressing linear equality constraints

A projection onto a complement gives one equation per coordinate of
the original variable space. This bound holds even if the original
system of homogeneous tests is infinite. For a nonempty affine space
the same construction applies to the directions, followed by translation.
-/
namespace IntervalSums
open Finset

variable {C : Type*} [Fintype C]

/-- Every linear subspace can be specified by at most one homogeneous
equation per variable. Zero rows may be retained. -/
theorem linear_rows (V : Submodule ℝ (C → ℝ)) :
    ∃ row : C → C → ℝ, ∀ w : C → ℝ, w ∈ V ↔ ∀ i, ∑ c, w c * row i c = 0 := by
  classical
  obtain ⟨W,h⟩ := V.exists_isCompl
  let L := Submodule.projection W V h.symm
  refine ⟨fun i c => L (Pi.single c 1) i, fun w => ?_⟩
  have hw : w ∈ V ↔ L w = 0 := (Submodule.projection_apply_eq_zero_iff h.symm).symm
  rw [hw,funext_iff]
  refine forall_congr' fun i => ?_
  have hi : L w i = ∑ c, w c * L (Pi.single c 1) i := by
    calc
      _ = ∑ c, L (Pi.single c (w c)) i := by rw [← Finset.sum_apply _ _ (fun c => L (Pi.single c (w c))),← map_sum,univ_sum_single]
      _ = _ := by
        apply sum_congr rfl
        intro c _
        have he : (Pi.single c (w c) : C → ℝ) = w c • (Pi.single c 1 : C → ℝ) := by
          rw [← Pi.single_smul,smul_eq_mul,mul_one]
        rw [he,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [hi,Pi.zero_apply]

/-- No finiteness assumption is needed on the original test index. -/
theorem homogeneous_rows {ι : Sort*} (test : ι → C → ℝ) :
    ∃ row : C → C → ℝ, ∀ w : C → ℝ,
      (∀ j, ∑ c, w c * test j c = 0) ↔ ∀ i, ∑ c, w c * row i c = 0 := by
  let V : Submodule ℝ (C → ℝ) :=
    { carrier := {w | ∀ j, ∑ c, w c * test j c = 0}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv j
        simp only [Pi.add_apply,add_mul,sum_add_distrib,hu j,hv j,add_zero]
      smul_mem' := by
        intro a u hu j
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hu j,mul_zero] }
  exact linear_rows V

/-- Translating the direction equations by one feasible point does
not increase the number of equality constraints. -/
theorem affine_rows (V : AffineSubspace ℝ (C → ℝ)) (hV : (V : Set (C → ℝ)).Nonempty) :
    ∃ (row : C → C → ℝ) (rhs : C → ℝ), ∀ w : C → ℝ,
      w ∈ V ↔ ∀ i, ∑ c, w c * row i c = rhs i := by
  obtain ⟨v,hv⟩ := hV
  obtain ⟨row,hrow⟩ := linear_rows V.direction
  refine ⟨row,fun i => ∑ c, v c * row i c,fun w => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (show v ∈ V from hv) w,
    vsub_eq_sub,hrow]
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero]

end IntervalSums
