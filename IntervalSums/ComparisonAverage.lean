/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonPivots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error after averaging transcript laws across seeds

Only the marginal of each raw position needs to be independent of
the seed. The conditional laws given all transcripts can vary freely.
-/

namespace IntervalSums.Comparison
open Finset
noncomputable section

variable {d m U n : ℕ} {hU : 0 < U}

theorem weighted_bad (hd : d+10 ≤ U) (s : Number d → Finset (Number d))
    (hs : ∀ y, (s y).card ≤ m)
    (w : Number d → ℝ) (hw : ∀ y, 0 ≤ w y)
    (v : Seed U hU → Number d → ℝ) (hv : ∀ t y, v t y ≤ w y) :
    (∑ t, ∑ y, if t ∈ (s y).biUnion (mistakes hU y) then v t y else 0) * (U:ℝ)^32 ≤
      m * (Fintype.card (Seed U hU) : ℝ) * ∑ y, w y := by
  rw [sum_comm,sum_mul,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  let A := (s y).biUnion (mistakes hU y)
  have he : (A.card : ℝ) * U^32 ≤ m * (Fintype.card (Seed U hU) : ℝ) := by
    exact_mod_cast (union_bound hU hd y (s y)).trans (Nat.mul_le_mul_right _ (hs y))
  rw [sum_ite_mem,univ_inter]
  apply (mul_le_mul_of_nonneg_right
    (sum_le_sum (s := A) (fun t _ => hv t y)) (by positivity : 0 ≤ (U:ℝ)^32)).trans
  rw [sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (hw y)

namespace Clipped

variable {X : Type} [Fintype X] {B : Bins d m}
    (Z : ∀ t : Seed U hU, X → Clipped B t n)
    (w : Fin n → Number d → ℝ)

/-- The common marginals may be unnormalized. -/
def Common : Prop := ∀ t i y, ∑ x, (Z t x).w i y = w i y

theorem risk_sum (hd : d+10 ≤ U) (hc : Common Z w) (i : Fin n) :
    (∑ t, ∑ x, (Z t x).risk i) * (U:ℝ)^32 ≤
      m * (Fintype.card (Seed U hU) : ℝ) * ∑ y, w i y := by
  have hw (y) : 0 ≤ w i y := by
    rw [← hc (Classical.arbitrary (Seed U hU)) i y]
    exact sum_nonneg fun x _ => (Z _ x).pos i y
  have h := weighted_bad hd (fun _ => B.thresholds) (fun _ => B.thresholds_le)
    (w i) hw (fun _ : Seed U hU => w i) (fun _ _ => le_rfl)
  apply le_trans (le_of_eq _) h
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold risk mass
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases ht : t ∈ B.bad hU y
  · have ht' : t ∈ B.thresholds.biUnion (mistakes hU y) := ht
    simp only [if_pos ht,if_pos ht',hc t i y]
  have ht' : t ∉ B.thresholds.biUnion (mistakes hU y) := ht
  simp only [if_neg ht,if_neg ht',sum_const_zero]

theorem error_sum (hd : d+10 ≤ U) (hc : Common Z w) {M : ℝ}
    (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ x, ∑ i, (Z t x).error i) * (U:ℝ)^32 ≤
      2 * n^2 * m * (Fintype.card (Seed U hU) : ℝ) * M := by
  have h (t) (x) : ∑ i, (Z t x).error i ≤ n * (2 * ∑ i, (Z t x).risk i) := by
    simpa using sum_le_sum (s := univ) (fun i _ => (Z t x).error_le i)
  apply (mul_le_mul_of_nonneg_right
    (sum_le_sum fun t _ => sum_le_sum (fun x _ => h t x)) (by positivity : 0 ≤ (U:ℝ)^32)).trans
  have hr (i) := risk_sum Z w hd hc i
  simp_rw [ht] at hr
  have hs := sum_le_sum (s := univ) fun i _ => hr i
  rw [← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (∑ t, ∑ x, ∑ i, (Z t x).risk i) = ∑ i, ∑ t, ∑ x, (Z t x).risk i := by
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    exact sum_congr rfl fun t _ => sum_comm
  simp only [← mul_sum,he]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

/-- With at most n boundaries and U ≥ n, the expected number of
misclassified pivots per unit total mass is at most one. -/
theorem error_unit (hd : d+10 ≤ U) (hc : Common Z w) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, ∑ y, w i y = M) (hn : n ≤ U) (hm : m ≤ U) :
    (∑ t, ∑ x, ∑ i, (Z t x).error i) ≤ (Fintype.card (Seed U hU) : ℝ) * M := by
  have hp : (2:ℝ) ≤ U := by exact_mod_cast (show 2 ≤ U by omega)
  have hb : (2:ℝ) * n^2 * m ≤ (U:ℝ)^32 := by
    calc
      _ ≤ (U:ℝ) * U^2 * U := by gcongr
      _ = (U:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (U:ℝ)^32)
  apply (error_sum Z w hd hc ht).trans
  rw [mul_comm _ ((U:ℝ)^32),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) hM

end Clipped

namespace Transcript

variable {X : Type} [Fintype X] {B : Bins d m}
    (Z : ∀ t : Seed U hU, X → Transcript B t n)
    (w : Fin n → Number d → ℝ)

/-- The common marginals may be unnormalized. -/
def Common : Prop := ∀ t i y, ∑ x, (Z t x).w i y = w i y

theorem risk_sum (hd : d+10 ≤ U) (hc : Common Z w) (i : Fin n) :
    (∑ t, ∑ x, (Z t x).risk i) * (U:ℝ)^32 ≤
      m * (Fintype.card (Seed U hU) : ℝ) * ∑ y, w i y :=
  Clipped.risk_sum (fun t x => (Z t x).toClipped) w hd hc i

theorem error_sum (hd : d+10 ≤ U) (hc : Common Z w) {M : ℝ}
    (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ x, ∑ i, (Z t x).error i) * (U:ℝ)^32 ≤
      2 * n^2 * m * (Fintype.card (Seed U hU) : ℝ) * M :=
  Clipped.error_sum (fun t x => (Z t x).toClipped) w hd hc ht

theorem error_unit (hd : d+10 ≤ U) (hc : Common Z w) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, ∑ y, w i y = M) (hn : n ≤ U) (hm : m ≤ U) :
    (∑ t, ∑ x, ∑ i, (Z t x).error i) ≤ (Fintype.card (Seed U hU) : ℝ) * M :=
  Clipped.error_unit (fun t x => (Z t x).toClipped) w hd hc hM ht hn hm

end Transcript
end
end IntervalSums.Comparison
