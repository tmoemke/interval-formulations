/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpret

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Feasibility of the supplemental entries for every accepted word

A single shift can have negative fee slack. We identify the mean
of that column with the shift allowance before invoking positivity.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)
    (level : I → ℕ) (anchor : I × Bool → ℕ) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)
    (hl : ∀ i, level i = (Scale.levels P V).height i)
    (ha : ∀ j, anchor j = if j.2 then (P.query j.1).b.val else (P.query j.1).a.val)
    (hk : Full.cap m ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (x : AcceptedWord P)

local notation "E₁" => heights P V μ hμ false
local notation "W₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H
local notation "sample" => TurnRead.pick P V k hε hε'

private theorem mean_fee (D : Heights n I V.H) (j : (I × Bool) ⊕ Z) :
    (∑ i, W₀ x i * Incidence.feeRow P V D M m (shifted P V (x,i)) j) =
      Direct.shiftSlack m M P V D x j := by
  cases j <;> simp only [Direct.shiftSlack,Incidence.feeRow,average,mul_sub,sum_sub_distrib,
    ← sum_mul,ShiftRows.normal,one_mul]

theorem localRows_average (j : Extra m M P V μ hμ weighted) :
    (∑ i, W₀ x i * localRows P V μ hμ weighted m M (shifted P V) (x,i) j) =
      supplement m M P V μ hμ weighted x j := by
  rcases j with j|j|j
  · rfl
  · rfl
  exact mean_fee P V m M x _ j

theorem codedRows_nonneg (j : CompressedExtra P V μ hμ m M) :
    0 ≤ ∑ i, W₀ x i * codedRows P V μ hμ m M (shifted P V) (x,i) j := by
  rcases j with j|j|j|j
  · exact averaged_nonneg W₀ (siteRecords m M E₁ (shifted P V)) (ShiftRows.nonneg _)
      (siteRecords_nonneg _ _ _ _) x (restoreSite E₁ j)
  · exact averaged_nonneg W₀ (Site.coverRows m E₁ (shifted P V)) (ShiftRows.nonneg _)
      (Site.coverRows_nonneg _ _ _) x j
  · exact averaged_nonneg W₀ (pairRecords m M P V μ hμ (shifted P V)) (ShiftRows.nonneg _)
      (pair_nonneg _ _ _ _ _ _ _) x j
  exact (shiftSlack_nonneg m M P V E₁ x j).trans_eq (mean_fee P V m M x E₁ j).symm

include hl ha hk

include ht in
theorem localExtra_nonneg (j : Extra m M P V μ hμ weighted) :
    0 ≤ ∑ i, W₀ x i * ((localExtra P V μ hμ weighted m M F level anchor T ht j).read.value
      (sample (x,i)) : ℝ) := by
  apply (supplement_nonneg m M P V μ hμ weighted x j).trans_eq
  rw [← localRows_average]
  refine sum_congr rfl fun i _ => congrArg (W₀ x i * ·) ?_
  have hi := (TurnRead.exact P V k hε hε' x.property i).choose_spec
  exact (localExtra_value P V μ hμ weighted m M F level anchor T ht hl ha
    (shifted P V) (x,i) hi.1 hi.2.2 hk j).symm

include ht' in
theorem codedExtra_nonneg (j : CompressedExtra P V μ hμ m M) :
    0 ≤ ∑ i, W₀ x i * ((codedExtra P V μ hμ m M F level anchor T ht' j).read.value
      (sample (x,i)) : ℝ) := by
  apply (codedRows_nonneg P V μ hμ m M x j).trans_eq
  refine sum_congr rfl fun i _ => congrArg (W₀ x i * ·) ?_
  have hi := (TurnRead.exact P V k hε hε' x.property i).choose_spec
  exact (codedExtra_value P V μ hμ m M F level anchor T ht' hl ha
    (shifted P V) (x,i) hi.1 hi.2.2 hk j).symm

end
end IntervalSums.TurnRead.Physical.Build
