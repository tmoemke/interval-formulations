/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error at the worst address of each query

The outer norm can be any weighted real exponent between one and infinity.
The dual first adds absolute coefficients at all addresses of a query.
The weight of that query then appears in the denominator of its dual
coordinate. Empty fibers contribute zero.
-/
namespace IntervalSums.Mixed
open Finset
noncomputable section
open Classical

inductive Exponent
  | one
  | finite (p : ℝ) (hp : 1 < p)
  | infty

def Exponent.conj : Exponent → Exponent
  | .one => .infty
  | .infty => .one
  | .finite p hp => .finite (Real.conjExponent p) (Real.HolderConjugate.conjExponent hp).symm.lt

variable {I D E : Type} [Fintype I] [Nonempty I] [Fintype D]
    (query : D → I) (μ : I → ℝ)

def maxOf {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty f

section Max
variable {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ)

theorem at_le_max (j : J) : f j ≤ maxOf f := le_sup' f (mem_univ j)

theorem max_le {a : ℝ} (h : ∀ j, f j ≤ a) : maxOf f ≤ a :=
  sup'_le univ_nonempty _ (fun j _ => h j)

theorem max_attained : ∃ j, f j = maxOf f := by
  obtain ⟨j, _, he⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨j, he.symm⟩

end Max

def test (z : D → ℝ) (i : I) : Option D → ℝ
  | none => 0
  | some d => if query d = i then |z d| else 0

def delta (z : D → ℝ) (i : I) := maxOf (test query z i)

def alpha (w : D → ℝ) (i : I) :=
  ∑ d, if query d = i then |w d| else 0

def density (w : D → ℝ) (i : I) := alpha query w i / μ i

/-- Only used on nonnegative vectors. -/
def outer : Exponent → (I → ℝ) → ℝ
  | .one, x => ∑ i, μ i * x i
  | .infty, x => maxOf x
  | .finite p _, x => (∑ i, μ i * x i ^ p) ^ (1 / p)

def primal (p : Exponent) (z : D → ℝ) := outer μ p (delta query z)

def dual (p : Exponent) (w : D → ℝ) := outer μ p.conj (density query μ w)

/-- One directed inclusion in equation (1), with identical letter marginals. -/
def Covers (p : Exponent) (ε : ℝ) (P Q : Set (E × (D → ℝ))) : Prop :=
  ∀ e v, (e,v) ∈ P → ∃ u, (e,u) ∈ Q ∧ primal query μ p (v-u) ≤ ε

def Approx (p : Exponent) (ε : ℝ) (P Q : Set (E × (D → ℝ))) : Prop :=
  Covers query μ p ε P Q ∧ Covers query μ p ε Q P

section
omit [Fintype I] [Nonempty I]
theorem delta_nonneg (z : D → ℝ) (i : I) : 0 ≤ delta query z i :=
  at_le_max (test query z i) none

theorem abs_le_delta (z : D → ℝ) (d : D) : |z d| ≤ delta query z (query d) := by
  simpa only [delta, test, ite_true] using at_le_max (test query z (query d)) (some d)

theorem delta_le {z : D → ℝ} {a : ℝ} {i : I} (ha : 0 ≤ a)
    (h : ∀ d, query d = i → |z d| ≤ a) : delta query z i ≤ a := by
  apply max_le
  rintro (_|d)
  · exact ha
  · rw [test]
    split
    · exact h d ‹_›
    · exact ha

theorem alpha_nonneg (w : D → ℝ) (i : I) : 0 ≤ alpha query w i :=
  sum_nonneg fun d _ => by split <;> simp

end

section
omit [Nonempty I]
theorem group (w : D → ℝ) (x : I → ℝ) :
    (∑ d, |w d| * x (query d)) = ∑ i, alpha query w i * x i := by
  simp only [alpha, sum_mul]
  rw [sum_comm (s := (univ : Finset I))]
  simp [ite_mul]

theorem sum_alpha (w : D → ℝ) : (∑ i, alpha query w i) = ∑ d, |w d| := by
  simpa using (group query w (fun _ => 1)).symm

end

section
omit [Fintype I] [Nonempty I]
variable {μ}
theorem density_nonneg (hμ : ∀ i, 0 < μ i) (w : D → ℝ) (i : I) :
    0 ≤ density query μ w i := div_nonneg (alpha_nonneg query w i) (hμ i).le

theorem weighted_density (hμ : ∀ i, 0 < μ i) (w : D → ℝ) (i : I) :
    μ i * density query μ w i = alpha query w i := by
  rw [density, mul_div_cancel₀ _ (hμ i).ne']

end

variable {μ}
theorem dual_infty (hμ : ∀ i, 0 < μ i) (w : D → ℝ) :
    dual query μ .infty w = ∑ d, |w d| := by
  unfold dual
  simp only [Exponent.conj, outer, weighted_density query hμ, sum_alpha]

theorem outer_nonneg (hμ : ∀ i, 0 < μ i) (p : Exponent) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ outer μ p x := by
  cases p with
  | one => exact sum_nonneg fun i _ => mul_nonneg (hμ i).le (hx i)
  | infty =>
    obtain ⟨i, hi⟩ := max_attained x
    exact (hx i).trans_eq hi
  | finite p _ =>
    exact Real.rpow_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hμ i).le (Real.rpow_nonneg (hx i) p)) _

theorem primal_nonneg (hμ : ∀ i, 0 < μ i) (p : Exponent) (z : D → ℝ) :
    0 ≤ primal query μ p z := outer_nonneg hμ p (delta_nonneg query z)

theorem dual_nonneg (hμ : ∀ i, 0 < μ i) (p : Exponent) (w : D → ℝ) :
    0 ≤ dual query μ p w := outer_nonneg hμ p.conj (density_nonneg query hμ w)

theorem outer_mono (hμ : ∀ i, 0 < μ i) (p : Exponent) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : outer μ p x ≤ outer μ p y := by
  cases p with
  | one => exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hμ i).le
  | infty => exact max_le x fun i => (hxy i).trans (at_le_max y i)
  | finite p hp =>
    have hp' : 0 < p := zero_lt_one.trans hp
    exact Real.rpow_le_rpow
      (sum_nonneg fun i _ => mul_nonneg (hμ i).le (Real.rpow_nonneg (hx i) p))
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx i) (hxy i) hp'.le) (hμ i).le) (one_div_pos.mpr hp').le

theorem outer_const (hsum : ∑ i, μ i = 1) (p : Exponent) {a : ℝ} (ha : 0 ≤ a) :
    outer μ p (fun _ => a) = a := by
  cases p with
  | one => rw [outer, ← sum_mul, hsum, one_mul]
  | infty =>
    obtain ⟨i,hi⟩ := max_attained (fun _ : I => a)
    exact hi.symm
  | finite p hp =>
    rw [outer, ← sum_mul, hsum, one_mul, one_div,
      Real.rpow_rpow_inv ha (zero_lt_one.trans hp).ne']

theorem primal_le_uniform (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1)
    (p : Exponent) {z : D → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hz : ∀ d, |z d| ≤ ε) :
    primal query μ p z ≤ ε :=
  (outer_mono hμ p (delta_nonneg query z) (y := fun _ => ε)
    fun _ => delta_le query hε fun d _ => hz d).trans_eq (outer_const hsum p hε)

theorem outer_mul (hμ : ∀ i, 0 < μ i) (p : Exponent) {a : ℝ} (ha : 0 ≤ a)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    outer μ p (fun i => a * x i) = a * outer μ p x := by
  cases p with
  | one =>
    rw [outer, outer, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | infty =>
    rw [outer, outer]
    apply le_antisymm (max_le _ fun i => mul_le_mul_of_nonneg_left (at_le_max x i) ha)
    obtain ⟨i, hi⟩ := max_attained x
    rw [← hi]
    exact at_le_max (fun i => a * x i) i
  | finite p hp =>
    have he : (∑ i, μ i * (a * x i) ^ p) = a ^ p * ∑ i, μ i * x i ^ p := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [Real.mul_rpow ha (hx i), mul_left_comm]
    rw [outer, outer, he, Real.mul_rpow (Real.rpow_nonneg ha _)
      (sum_nonneg fun i _ => mul_nonneg (hμ i).le (Real.rpow_nonneg (hx i) p)),
      one_div, Real.rpow_rpow_inv ha (zero_lt_one.trans hp).ne']

end
end IntervalSums.Mixed
