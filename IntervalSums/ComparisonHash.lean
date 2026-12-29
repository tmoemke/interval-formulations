/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonBits
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Short randomized tests for equality of prefixes

A step needs just two independent field elements. One evaluates a
polynomial, and the other multiplies its value before reading the low
ten bits. Equality of those bits forces the difference of the two
representatives to be a small signed multiple of 1024. This eliminates
the need for a random additive shift.
-/

namespace IntervalSums.Comparison
open Finset Polynomial

variable {d p U : ℕ}

theorem prime_exists (hU : 0 < U) :
    ∃ p : ℕ, Nat.Prime p ∧ 4096*U < p ∧ p ≤ 8192*U := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (4096*U) (by omega)
  exact ⟨p,hp,h₁,by omega⟩

abbrev Key (p : ℕ) := ZMod p × ZMod p

def value (y : Number d) (e : ℕ) (z : ZMod p) : ZMod p :=
  ∑ i ∈ range e, if bit y i then z^i else 0

def residue (v : ZMod p) : Fin 1024 := ⟨v.val % 1024,Nat.mod_lt _ (by decide)⟩

def probe (key : Key p) (y : Number d) (e : ℕ) := residue (key.2 * value y e key.1)

def test (key : Key p) (y a : Number d) (e : ℕ) : Bool :=
  decide (e ≤ d) && decide (probe key y e = probe key a e)

theorem test_true (key : Key p) (y a : Number d) {e : ℕ} (he : e ≤ lcp y a) :
    test key y a e = true := by
  obtain ⟨hd,h⟩ := (prefix_iff y a e).mp he
  have heq : value y e key.1 = value a e key.1 := by
    refine sum_congr rfl fun i hi => ?_
    rw [(head_eq y a hd).mp h i (mem_range.mp hi)]
  simp [test,hd,probe,heq]

noncomputable def poly (p : ℕ) (y : Number d) (e : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range e, if bit y i then X^i else 0

theorem poly_eval (y : Number d) (e : ℕ) (z : ZMod p) :
    (poly p y e).eval z = value y e z := by
  rw [poly,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

variable [Fact p.Prime]

theorem poly_coeff (y : Number d) {e i : ℕ} (hi : i < e) :
    (poly p y e).coeff i = if bit y i then 1 else 0 := by
  rw [poly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · split <;> simp
  intro j _ hj
  split <;> simp [coeff_X_pow,Ne.symm hj]

theorem poly_degree (y : Number d) (e : ℕ) : (poly p y e).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  split
  · rw [natDegree_X_pow]
    exact (mem_range.mp hi).le
  simp

theorem roots_le (y a : Number d) {e : ℕ} (hd : e ≤ d) (he : lcp y a < e) :
    (univ.filter fun z : ZMod p => value y e z = value a e z).card ≤ d := by
  have hn : poly p y e - poly p a e ≠ 0 := by
    intro h
    apply he.not_ge
    apply (prefix_iff y a e).mpr
    refine ⟨hd,(head_eq y a hd).mpr ?_⟩
    intro i hi
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff i) (sub_eq_zero.mp h)
    rw [poly_coeff y hi,poly_coeff a hi] at hc
    cases hy : bit y i <;> cases ha : bit a i <;> simp_all only [ite_true, Bool.false_eq_true,
      ite_false,one_ne_zero,zero_ne_one]
  have sub : (univ.filter fun z : ZMod p => value y e z = value a e z) ⊆
      (poly p y e - poly p a e).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,eval_sub,poly_eval,poly_eval]
    exact sub_eq_zero.mpr (mem_filter.mp hz).2
  exact (card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le ..).trans ((max_le (poly_degree y e) (poly_degree a e)).trans hd))))

private theorem residue_ordered {x y : ZMod p} (h : residue x = residue y) (hy : y.val ≤ x.val) :
    ∃ b : Fin (p/1024+1), x - y = 1024 * (b.val : ZMod p) := by
  have hm : x.val % 1024 = y.val % 1024 := congrArg Fin.val h
  have hx := ZMod.val_lt x
  let k := x.val/1024 - y.val/1024
  have he : x.val = y.val + 1024*k := by unfold k; omega
  refine ⟨⟨k,by unfold k; omega⟩,?_⟩
  have he' := congrArg (fun i : ℕ => (i : ZMod p)) he
  push_cast at he'
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he'
  exact sub_eq_iff_eq_add'.mpr he'

theorem multipliers_le {x y : ZMod p} (h : x ≠ y) :
    (univ.filter fun A : ZMod p => residue (A*x) = residue (A*y)).card ≤ 2*(p/1024+1) := by
  let f (z : Bool × Fin (p/1024+1)) : ZMod p :=
    (if z.1 then 1024 * (z.2.val : ZMod p) else -(1024 * (z.2.val : ZMod p))) / (x-y)
  have sub : (univ.filter fun A : ZMod p => residue (A*x) = residue (A*y)) ⊆ univ.image f := by
    intro A hA
    have he := (mem_filter.mp hA).2
    rcases le_total (A*y).val (A*x).val with hle|hle
    · obtain ⟨b,hb⟩ := residue_ordered he hle
      refine mem_image.mpr ⟨(true,b),mem_univ _,?_⟩
      simp [f,div_eq_iff (sub_ne_zero.mpr h),mul_sub,hb]
    obtain ⟨b,hb⟩ := residue_ordered he.symm hle
    refine mem_image.mpr ⟨(false,b),mem_univ _,?_⟩
    simp [f,div_eq_iff (sub_ne_zero.mpr h),mul_sub,← hb]
  apply (card_le_card sub).trans
  exact card_image_le.trans (by simp)

theorem hash_errors (y a : Number d) {e : ℕ} (hd : e ≤ d) (he : lcp y a < e) :
    (∑ key : Key p, if probe key y e = probe key a e then 1 else 0 : ℕ) ≤
      (d + 2*(p/1024+1)) * p := by
  rw [Fintype.sum_prod_type]
  let r (z : ZMod p) := if value y e z = value a e z then 1 else 0
  have aux (z : ZMod p) :
      (∑ A : ZMod p, if probe (z,A) y e = probe (z,A) a e then 1 else 0 : ℕ) ≤
        r z * p + 2*(p/1024+1) := by
    rw [sum_boole,Nat.cast_id]
    by_cases h : value y e z = value a e z
    · simp [probe,h,r,ZMod.card]
    simpa [r,h,probe] using multipliers_le h
  apply (sum_le_sum (s := univ) (fun z _ => aux z)).trans
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,ZMod.card,smul_eq_mul,add_mul,
    Nat.mul_comm p]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right p (by
    simp only [r,sum_boole,Nat.cast_id]
    exact roots_le y a hd he)) _

theorem test_error (hd : d+10 ≤ U) (hp : 4096*U < p) (y a : Number d) (e : ℕ) :
    128 * (∑ key : Key p, if test key y a e = decide (e ≤ lcp y a) then 0 else 1 : ℕ)
      ≤ Fintype.card (Key p) := by
  by_cases he : e ≤ lcp y a
  · simp [he,test_true _ _ _ he]
  by_cases hu : e ≤ d
  · have eq (key : Key p) :
        (if test key y a e = decide (e ≤ lcp y a) then 0 else 1 : ℕ) =
        if probe key y e = probe key a e then 1 else 0 := by
      by_cases h : probe key y e = probe key a e <;> simp [h,test,he,hu]
    simp only [eq]
    apply (Nat.mul_le_mul_left 128 (hash_errors (p := p) y a hu (lt_of_not_ge he))).trans
    rw [← Nat.mul_assoc, Fintype.card_prod,ZMod.card]
    exact Nat.mul_le_mul_right _ (by omega)
  simp [test,hu,he]

end IntervalSums.Comparison
