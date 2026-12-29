/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From local choices to the mass of every enlarged tuple

At each ordinary tuple enumerate the possible address draws and the
earlier observations. A choice has a fixed nonnegative coefficient.
The batch supplies its remaining word-dependent mass and all the
labels needed to construct the enlarged tuple. A constructor may reject
an inconsistent answer. These choices do not index LP variables.
-/
namespace IntervalSums.Upper.NamedKey.Layout
open Classical Finset Flow Signed
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J V T : Type} (A : Layout n m P r e Ω J)

structure Choices (T : Type) where
  Y : Type
  finite : Fintype Y
  coefficient : Y → ℝ
  nonneg : ∀ i, 0 ≤ coefficient i
  batch : Y → A.Batch
  make : ∀ i, (batch i).Answers → Option T

attribute [instance] Choices.finite

namespace Choices
variable {A} (D : V → A.Choices T) [Fintype V] [DecidableEq T]

def terms (t : T) : A.Terms where
  Y := Σ v, (D v).Y
  finite := inferInstance
  batch p := (D p.1).batch p.2
  pay p y := if (D p.1).make p.2 y = some t then (D p.1).coefficient p.2 else 0
  pos p _ := ite_nonneg ((D p.1).nonneg p.2) le_rfl

def test (d : A.Choices T) (ω : Ω) (f : T → ℝ) :=
  ∑ i, (d.batch i).weight ω *
    (d.coefficient i * ((d.make i ((d.batch i).answers ω)).elim 0 f))

def mass (ω : Ω) (t : T) := (terms D t).value ω

theorem test_mass (ω : Ω) (t : T) :
    mass D ω t = ∑ v, (D v).test ω (fun u => if u = t then 1 else 0) := by
  unfold mass Terms.value terms
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  dsimp only
  cases h : (D v).make i (((D v).batch i).answers ω) <;> simp [mul_ite]

theorem test_all [Fintype T] (ω : Ω) (f : T → ℝ) :
    ∑ t, mass D ω t * f t = ∑ v, (D v).test ω f := by
  simp only [test_mass,test,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases h : (D v).make i (((D v).batch i).answers ω) <;>
    simp [ite_mul,mul_ite]

theorem mass_nonneg [Fintype Ω] (ω : Ω) (t : T) : 0 ≤ mass D ω t := by
  let p := fun u : Ω => if u = ω then (1:ℝ) else 0
  have hp : Positive p A.records := by
    intro c
    simpa [table,eval,p,ite_mul] using A.records_nonneg ω c
  simpa [eval,p,ite_mul,mass] using (terms D t).observable p hp

omit [DecidableEq T] in
theorem test_sub (d : A.Choices T) (ω : Ω) (f g : T → ℝ) :
    d.test ω (fun t => f t - g t) = d.test ω f - d.test ω g := by
  unfold test
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases d.make i ((d.batch i).answers ω) <;> simp [mul_sub]

end Choices
end
end IntervalSums.Upper.NamedKey.Layout
