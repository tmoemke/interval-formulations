/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateMembers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sorting and duplicate rejection on concrete lists

Any ordering of the generated records can be used. The result is the
list consumed by the supplemental readers and the frame, and the bound
counts visits and key comparisons, including equality comparisons.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

theorem two_cost {A B : Type} [Flat A] [Flat B] (xs : List A) (ys : List B)
    {t : ℕ} (ht : xs.length + ys.length ≤ t) :
    xs.length + ys.length + (Flat.arrange xs).2 + (Flat.arrange ys).2 ≤ charge t := by
  rw [add_assoc,charge]
  refine Nat.add_le_add ht (le_trans ?_ (Nat.pow_le_pow_left ht 2))
  refine (Nat.add_le_add (Flat.arrange_size xs).2 (Flat.arrange_size ys).2).trans ?_
  nlinarith [Nat.zero_le (xs.length * ys.length)]

variable {n m M e : ℕ} {S A I Z : Type} [Fintype I] [Fintype Z] [Flat I] [Flat Z]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)
    (p : FramePlan n m M e)

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

theorem local_lists :
    (Build.localExtraList P V μ hμ weighted m M F T ht).length + p.candidates.length ≤
      localWork m M P V μ hμ weighted + FramePlan.proposals m M e :=
  Nat.add_le_add ((Build.localExtraList_complete P V μ hμ weighted m M F T ht).length.trans_le
    (local_members m M P V μ hμ weighted)) p.candidates_le

theorem coded_lists :
    (Build.codedExtraList P V μ hμ m M F T ht').length + p.candidates.length ≤
      codedWork m M P V μ hμ + FramePlan.proposals m M e :=
  Nat.add_le_add ((Build.codedExtraList_complete P V μ hμ m M F T ht').length.trans_le
    (coded_members m M P V μ hμ)) p.candidates_le

theorem frame_order (ys : List p.Column) (hy : ∀ y, y ∈ ys) :
    (Flat.arrange ys).1 = p.candidates :=
  letI := p.alphabet
  Flat.arrange_all ys hy

theorem local_order (xs : List (Extra m M P V μ hμ weighted)) (ys : List p.Column)
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hxy : xs.length + ys.length ≤ localWork m M P V μ hμ weighted + FramePlan.proposals m M e) :
    letI := Incidence.siteKey m M E₀ T ht
    letI := Literal.pairsKey m M P V μ hμ weighted F T ht
    (Flat.arrange xs).1 = Build.localExtraList P V μ hμ weighted m M F T ht ∧
    (Flat.arrange ys).1 = p.candidates ∧
    xs.length + ys.length + (Flat.arrange xs).2 + (Flat.arrange ys).2 ≤
      charge (localWork m M P V μ hμ weighted + FramePlan.proposals m M e) :=
  letI := Build.localExtraAlphabet P V μ hμ weighted m M F T ht
  letI := Incidence.siteKey m M E₀ T ht
  letI := Literal.pairsKey m M P V μ hμ weighted F T ht
  ⟨Flat.arrange_all xs hx,frame_order m M p ys hy,two_cost xs ys hxy⟩

theorem coded_order (xs : List (Build.CompressedExtra P V μ hμ m M)) (ys : List p.Column)
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hxy : xs.length + ys.length ≤ codedWork m M P V μ hμ + FramePlan.proposals m M e) :
    letI := Incidence.smallSiteKey m M E₁ T ht'
    letI := Literal.sliceKey m M P V μ hμ F T ht'
    (Flat.arrange xs).1 = Build.codedExtraList P V μ hμ m M F T ht' ∧
    (Flat.arrange ys).1 = p.candidates ∧
    xs.length + ys.length + (Flat.arrange xs).2 + (Flat.arrange ys).2 ≤
      charge (codedWork m M P V μ hμ + FramePlan.proposals m M e) :=
  letI := Build.codedExtraAlphabet P V μ hμ m M F T ht'
  letI := Incidence.smallSiteKey m M E₁ T ht'
  letI := Literal.sliceKey m M P V μ hμ F T ht'
  ⟨Flat.arrange_all xs hx,frame_order m M p ys hy,two_cost xs ys hxy⟩

end IntervalSums.Signed.Gram.Candidates
