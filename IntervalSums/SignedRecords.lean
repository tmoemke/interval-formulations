/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LinearRows
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single LP retaining the linear identities of truthful records

Use a coordinate for every local record and keep the output coordinates
separately. Intersect the affine hull of the truthful vectors with the
nonnegative orthant on the record coordinates only. The coefficients
in a representation by truthful vectors are allowed either sign. They
are witnesses to linear identities and do not occur as LP variables.

The dimension bound is independent of the number of truthful vectors.
It does not give a procedure for finding the equations efficiently.
-/
namespace IntervalSums.Signed
open Finset Classical
noncomputable section

variable {Ω C D I : Type} [Fintype Ω]

def eval (p : Ω → ℝ) (f : Ω → ℝ) := ∑ ω, p ω * f ω

def table (p : Ω → ℝ) (M : Ω → C → ℝ) (c : C) := eval p (fun ω => M ω c)

def Positive (p : Ω → ℝ) (M : Ω → C → ℝ) := ∀ c, 0 ≤ table p M c

theorem swap [Fintype I] (p : Ω → ℝ) (f : Ω → I → ℝ) (g : I → ℝ) :
    ∑ i, table p f i * g i = eval p (fun ω => ∑ i, f ω i * g i) := by
  simp only [table,eval,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem subspace (p : Ω → ℝ) (V : Submodule ℝ (C → ℝ))
    (M : Ω → C → ℝ) (h : ∀ ω, M ω ∈ V) : table p M ∈ V := by
  have he : table p M = ∑ ω, p ω • M ω := by
    funext c
    simp [table,eval,sum_apply]
  rw [he]
  exact V.sum_mem fun ω _ => V.smul_mem (p ω) (h ω)

variable (M : Ω → C → ℝ) (Y : Ω → D → ℝ)

abbrev Fields (C D : Type) := Option (C ⊕ D)

def pack (t : ℝ) (w : C → ℝ) (y : D → ℝ) : Fields C D → ℝ
  | none => t
  | some (.inl c) => w c
  | some (.inr d) => y d

def lift : (Ω → ℝ) →ₗ[ℝ] (Fields C D → ℝ) where
  toFun p := pack (∑ ω, p ω) (table p M) (table p Y)
  map_add' p q := by
    funext i
    rcases i with _|(_|_) <;> simp [pack,table,eval,add_mul,sum_add_distrib]
  map_smul' a p := by
    funext i
    rcases i with _|(_|_) <;> simp [pack,table,eval,mul_assoc,mul_sum]

def projects (y : D → ℝ) : Prop :=
  ∃ p : Ω → ℝ, (∑ ω, p ω) = 1 ∧ Positive p M ∧ table p Y = y

theorem of_point (ω : Ω) (h : ∀ c, 0 ≤ M ω c) : projects M Y (Y ω) := by
  refine ⟨fun v => if v = ω then 1 else 0,by simp,fun c => ?_,?_⟩
  · simpa [table,eval,ite_mul] using h c
  funext d
  simp [table,eval,ite_mul]

theorem of_mixture (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (h : ∀ ω c, 0 ≤ M ω c) : projects M Y (table p Y) :=
  ⟨p,ht,fun c => sum_nonneg fun ω _ => mul_nonneg (hp ω) (h ω c),rfl⟩

/-- Only records and reported outputs occur in the constraints, along
with a constant. This works also when no truthful vector exists. -/
theorem formulation [Fintype C] [Fintype D] :
    ∃ row : Fields C D → Fields C D → ℝ, ∀ y, projects M Y y ↔
      ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧ ∀ i, ∑ j, pack 1 w y j * row i j = 0 := by
  obtain ⟨row,hrow⟩ := linear_rows (LinearMap.range (lift M Y))
  refine ⟨row,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨p,ht,hp,rfl⟩
    refine ⟨table p M,hp,(hrow _).mp ⟨p,?_⟩⟩
    change pack (∑ ω, p ω) _ _ = _
    rw [ht]
  rintro ⟨w,hw,he⟩
  obtain ⟨p,hp⟩ := (hrow _).mpr he
  refine ⟨p,congrFun hp none,fun c => ?_,funext fun d => congrFun hp (some (.inr d))⟩
  exact (show table p M c = w c from congrFun hp (some (.inl c))).symm ▸ hw c

theorem fields [Fintype C] [Fintype D] :
    Fintype.card (Fields C D) = Fintype.card C + Fintype.card D + 1 := by
  simp [Fields]

end
end IntervalSums.Signed
