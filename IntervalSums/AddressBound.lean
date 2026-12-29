/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Separation
public import IntervalSums.CompactLP
public import IntervalSums.CompactSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An alternative bound when a query has few addresses

Give each address the norm of its unit vector as its weight. The sum of
these weights controls the extra precision needed by the fixed-weight LP.
For the outer one-norm this sum is the probability-weighted mean number
of addresses per query. It need not be bounded for general instances.
-/
namespace IntervalSums.AddressBound
open Finset Mixed Classical
noncomputable section

variable {I D : Type} [Fintype I] [Nonempty I] [Fintype D]
    (q : D → I) (μ : I → ℝ) (p : Exponent)

def unitVec (d : D) (j : D) : ℝ := if j = d then 1 else 0
def weight (d : D) := primal q μ p (unitVec d)

omit [Fintype I] [Nonempty I] in
theorem delta_unit (d : D) (i : I) :
    delta q (unitVec d) i = if q d = i then 1 else 0 := by
  split
  · rename_i h
    subst i
    refine le_antisymm (delta_le q zero_le_one fun j _ => ?_) ?_
    · unfold unitVec; split <;> norm_num
    · simpa [unitVec] using abs_le_delta q (unitVec d) d
  · rename_i h
    refine le_antisymm (delta_le q le_rfl fun j hj => ?_) (delta_nonneg ..)
    have hne : j ≠ d := by rintro rfl; contradiction
    simp [unitVec,hne]

theorem weight_one (d : D) : weight q μ .one d = μ (q d) := by
  simp [weight,primal,outer,delta_unit,mul_ite]

theorem weight_finite (d : D) (r : ℝ) (hr : 1 < r) :
    weight q μ (.finite r hr) d = μ (q d) ^ (1/r) := by
  have hn : r ≠ 0 := by linarith
  simp [weight,primal,outer,delta_unit,apply_ite (fun x : ℝ => x ^ r),Real.zero_rpow hn,mul_ite]

theorem weight_infty (d : D) : weight q μ .infty d = 1 := by
  change maxOf (delta q (unitVec d)) = 1
  refine le_antisymm (max_le _ fun i => ?_) ?_
  · rw [delta_unit]; split <;> norm_num
  · simpa [delta_unit] using at_le_max (delta q (unitVec d)) (q d)

theorem dominates (hμ : ∀ i, 0 < μ i) (x y : D → ℝ) :
    primal q μ p (x-y) ≤ Columns.dist (weight q μ p) x y := by
  let z := x-y
  have hs (s : Finset D) :
      primal q μ p (∑ d ∈ s, z d • unitVec d) ≤ ∑ d ∈ s, |weight q μ p d| * |z d| := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      have h := primal_smul q p hμ 0 z
      simp only [zero_smul,abs_zero,zero_mul] at h
      exact h.le
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha]
      apply (primal_add q p hμ _ _).trans
      apply add_le_add _ ih
      rw [primal_smul q p hμ,weight,abs_of_nonneg (primal_nonneg q hμ p (unitVec a)),mul_comm]
  have he : (∑ d, z d • unitVec d) = z := by
    ext d
    simp [sum_apply,unitVec,mul_ite]
  have h := hs univ
  rw [he] at h
  exact h

theorem covers {E : Type} (hμ : ∀ i, 0 < μ i) {η ε : ℝ}
    (hη : η * mass (weight q μ p) ≤ ε) {X Y : Set (E × (D → ℝ))}
    (h : Columns.near (weight q μ p) η X Y) : Covers q μ p ε X Y := by
  intro e v hv
  obtain ⟨u,hu,he⟩ := h e v hv
  exact ⟨u,hu,(dominates q μ p hμ v u).trans (he.trans hη)⟩

def factor := max 1 (mass (weight q μ p))

variable {n : ℕ} {A S : Type} [Fintype A] [Fintype S] (P : Instance n A S I D)

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000
set_option exponentiation.threshold 4096

/-- All lengths and exponents, with the additional factor in the exponent.
For bounded factor this gives the size bound in Theorem 1. -/
theorem formulation {ε : ℝ} (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hμ : ∀ i, 0 < μ i) :
    let q := fun d => (P.addr d).index
    let B := factor q μ p
    let w := weight q μ p
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/B/2),
      ((((Fintype.card (Compact.FlowState P U) + Fintype.card (Compact.Tuple P U w) + 1) : ℕ) : ℝ) ≤
        (2:ℝ)^((Compact.sizeConstant:ℝ)*B/ε) *
        (Compact.sizeParameter n (Fintype.card S) (Fintype.card A) (Fintype.card I) 1 : ℝ)^4096) ∧
      Approx q μ p ε (jointHull P) (Compact.polytope P U w) := by
  intro q B w
  have hb : 1 ≤ B := le_max_left ..
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have ha : 0 < ε/B := by positivity
  have ha' : ε/B ≤ 1 := (div_le_one hb').mpr (he'.trans hb)
  obtain ⟨U,hu⟩ := Scale.checked_reduction P hn (half_pos ha) (by linarith)
  obtain ⟨hf,hr⟩ := Compact.fixed_weights P U w hn ha ha' hu
  have hh : ε/B * mass w ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 (mass w)) ha.le).trans_eq (div_mul_cancel₀ _ hb'.ne')
  refine ⟨U,?_,covers q μ p hμ hh hf,covers q μ p hμ hh hr⟩
  rw [← div_div_eq_mul_div]
  exact Compact.flow_size P U w 1 ha ha'

end
end IntervalSums.AddressBound
