/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Linear formulations over finite sets of witnesses

The variables are the probabilities of individual witnesses. A row is a
linear inequality on these probabilities. The true and reported outputs
can use the same distribution, even when several witnesses represent the
same word.
-/
namespace IntervalSums
open Finset Classical
noncomputable section

variable {X Y T E D : Type} {n : ℕ} {A S I : Type}

def letters (x : Word n A) : (Fin n × A) → ℝ :=
  fun ia => if x ia.1 = ia.2 then 1 else 0

abbrev AcceptedWord (P : Instance n A S I D) := {x : Word n A // P.Accepted x}

def features (P : Instance n A S I D) (x : AcceptedWord P) :=
  (letters x.1, P.value x.1)

def jointHull (P : Instance n A S I D) := convexHull ℝ (Set.range (features P))

/-- Besides these rows there is one nonnegativity inequality per column,
and the equation specifying total probability one. -/
structure Lift (X T : Type) where
  row : T → X → ℝ
  rhs : T → ℝ

namespace Lift

variable [Fintype X] (L : Lift X T)

def size [Fintype T] (_ : Lift X T) := Fintype.card X + Fintype.card T

structure Feasible (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  bound : ∀ t, ∑ x, p x * L.row t x ≤ L.rhs t

def mean [AddCommGroup E] [Module ℝ E] (p : X → ℝ) (f : X → E) := ∑ x, p x • f x

def proj [AddCommGroup E] [Module ℝ E] (f : X → E) : Set E :=
  {z | ∃ p, L.Feasible p ∧ mean p f = z}

variable [AddCommGroup E] [Module ℝ E]

theorem convex (f : X → E) : Convex ℝ (L.proj f) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb h
  refine ⟨fun x => a * p x + b * q x, ⟨fun x =>
    add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x)), ?_, ?_⟩, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.total, hq.total, mul_one, mul_one, h]
  · intro t
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hp.bound t) ha)
      (mul_le_mul_of_nonneg_left (hq.bound t) hb)).trans (by rw [← add_mul, h, one_mul])
  · simp only [mean, add_smul, mul_smul, sum_add_distrib, smul_sum]

theorem proj_subset (f : Y → E) (label : X → Y) :
    L.proj (f ∘ label) ⊆ convexHull ℝ (Set.range f) := by
  rintro _ ⟨p,hp,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun x _ => hp.nonneg x) hp.total
    (fun x _ => subset_convexHull ℝ _ ⟨label x, rfl⟩)

/-- The shift map need not be injective. Accumulate all weights with the
same image before testing the rows. -/
theorem of_samples {B : Type} [Fintype B] (g : B → X) (w : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ t, ∑ i, w i * L.row t (g i) ≤ L.rhs t)
    (f : X → E) (y : E) (hy : ∀ i, f (g i) = y) : y ∈ L.proj f := by
  let p (x : X) := ∑ i, if g i = x then w i else 0
  refine ⟨p, ⟨fun x => sum_nonneg fun i _ => by split <;> simp [hw], ?_, ?_⟩, ?_⟩
  · unfold p
    rw [sum_comm]
    simpa using hs
  · intro t
    simp only [p, sum_mul]
    rw [sum_comm]
    simpa [ite_mul] using hb t
  · simp only [mean, p, sum_smul]
    rw [sum_comm]
    simp [ite_smul, hy, ← sum_smul, hs]

theorem of_column (x : X) (hx : ∀ t, L.row t x ≤ L.rhs t) (f : X → E) :
    f x ∈ L.proj f :=
  L.of_samples (fun _ : Unit => x) (fun _ => 1) (by simp) (by simp)
    (by simpa using hx) f _ (fun _ => rfl)

theorem exact_of_columns (f : Y → E) (label : X → Y)
    (h : ∀ y, f y ∈ L.proj (f ∘ label)) :
    L.proj (f ∘ label) = convexHull ℝ (Set.range f) :=
  Set.Subset.antisymm (L.proj_subset f label)
    (convexHull_min (by rintro _ ⟨y,rfl⟩; exact h y) (L.convex _))

def simplex (X : Type) : Lift X Empty := ⟨Empty.elim, Empty.elim⟩

theorem simplex_proj (f : X → E) :
    (simplex X).proj f = convexHull ℝ (Set.range f) :=
  (simplex X).exact_of_columns f id fun x =>
    (simplex X).of_column x (fun t => t.elim) f

theorem mean_eval (p : X → ℝ) (e : X → E) (v : X → D → ℝ) (d : D) :
    (mean p (fun x => (e x, v x))).2 d = ∑ x, p x * v x d := by
  simp [mean, Prod.snd_sum, sum_apply]

theorem mean_dist {p : X → ℝ} (hp : L.Feasible p) (e : X → E) (v u : X → D → ℝ) (d : D) :
    |(mean p (fun x => (e x, v x))).2 d - (mean p (fun x => (e x, u x))).2 d| ≤
      ∑ x, p x * |v x d - u x d| := by
  rw [mean_eval, mean_eval, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun x _ => by rw [abs_mul, abs_of_nonneg (hp.nonneg x)]

/-- One distribution gives a partner in each direction, retaining the
letter coordinates exactly. No convexity assumption on the error test. -/
theorem partners (e : X → E) (v u : X → D → ℝ) (ok : (D → ℝ) → (D → ℝ) → Prop)
    (h : ∀ p, L.Feasible p →
      ok (mean p (fun x => (e x, v x))).2 (mean p (fun x => (e x, u x))).2) :
    ∀ a z, (a,z) ∈ L.proj (fun x => (e x, v x)) →
      ∃ z', (a,z') ∈ L.proj (fun x => (e x, u x)) ∧ ok z z' := by
  rintro a z ⟨p,hp,he⟩
  have ha := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  refine ⟨_, ⟨p,hp,Prod.ext ?_ rfl⟩, ?_⟩
  · simpa only [mean, Prod.fst_sum, Prod.smul_mk] using ha
  · rw [← show _ = z from hz]
    exact h p hp

end Lift

/-- The small-length case of the binary upper bound is exact. -/
theorem binary_exact (P : Instance n Bool S I D) :
    (Lift.simplex (AcceptedWord P)).size ≤ 2^n ∧
    (Lift.simplex (AcceptedWord P)).proj (features P) = jointHull P := by
  refine ⟨?_, Lift.simplex_proj _⟩
  have h := Fintype.card_subtype_le P.Accepted
  simpa [Lift.size, AcceptedWord, Word, Fintype.card_fun] using h

end
end IntervalSums
