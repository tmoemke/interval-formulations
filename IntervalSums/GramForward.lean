/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transferring one inclusion from the LP on words

For each accepted word the grammar can put the prescribed weights on its
exact shifted trees. This specifies the whole projected point, including
the score coordinates. If these scores coincide with those of a valid
LP on words, its outer inclusion suffices to obtain the inner inclusion
for the grammar LP. No rounding of arbitrary legal trees is used here.
-/
namespace IntervalSums.Signed.Gram
open Classical Finset Mixed Flow Flow.TreeGram Flow.TreeGram.Automaton
open scoped Pointwise

variable {n : ℕ} {S A I Z C Ω : Type} [Fintype Ω]
    (M : Ω → C → ℝ) (Y : Ω → axes n A Z → ℝ)

theorem hit_scores {J : Type} [Fintype J] (x : J → Ω) (w : J → ℝ)
    (e : Fin n × A → ℝ) (v : Z → ℝ) (hw : ∑ j, w j = 1)
    (hm : ∀ c, 0 ≤ ∑ j, w j * M (x j) c)
    (he : ∀ j i, Y (x j) (.inl i) = e i)
    (hv : ∀ z, ∑ j, w j * Y (x j) (.inr z) = v z) :
    (e,v) ∈ region M Y := by
  classical
  let s (ω : Ω) := ∑ j, if x j = ω then w j else 0
  have hs (f : Ω → ℝ) : eval s f = ∑ j, w j * f (x j) := by
    simp only [eval,s,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  refine ⟨s,?_,?_,?_⟩
  · simpa [eval,hw] using hs (fun _ => 1)
  · intro c
    rw [table,hs]
    exact hm c
  funext i
  rw [table,hs]
  cases i with
  | inl i =>
    simp only [he,← sum_mul,hw,one_mul]
    rfl
  | inr z => exact hv z

variable [Fintype A] [Fintype Z] [Fintype I] [Nonempty I]
    (P : Instance n A S I Z) (p : Exponent) {μ : I → ℝ} {ε : ℝ}

theorem transfer_inside {D : Type} (R : AcceptedWord P → D → ℝ)
    (T : AcceptedWord P → Z → ℝ) (hμ : ∀ i, 0 < μ i) (hR : ∀ ω d, 0 ≤ R ω d)
    (ho : Covers (fun z => (P.addr z).index) μ p ε (Signed.region P R T) (jointHull P))
    (hi : ∀ ω : AcceptedWord P, (letters ω.val,T ω) ∈ region M Y) :
    Covers (fun z => (P.addr z).index) μ p ε (jointHull P) (region M Y) := by
  rw [covers_iff_subset]
  apply convexHull_min _ ((convex M Y).add
    ((convex_singleton _).prod (primal_ball_convex _ p hμ ε)))
  rintro _ ⟨ω,rfl⟩
  obtain ⟨u,hu,h⟩ := ho (letters ω.val) (T ω) (of_point R (outputs P T) ω (hR ω))
  rw [Upper.NamedKey.Program.letter_extreme P _ hu] at h
  have ha := primal_smul (fun z => (P.addr z).index) p hμ (-1) (T ω - P.value ω.val)
  simp only [neg_smul,one_smul,neg_sub,abs_neg,abs_one,one_mul] at ha
  exact Set.mem_add.mpr ⟨(letters ω.val,T ω),hi ω,(0,P.value ω.val - T ω),
    ⟨rfl,ha.trans_le h⟩,by simp [features]⟩

namespace Grammar
variable {k K : ℕ} [DecidableEq A] {P : Instance n A S I Z}
    {V : Scale.Reduction n (Scale.scales P) ε}
    (X : C → Test (TurnRead.Choice P V k)) (B : Z → Test (TurnRead.Choice P V k))
    [Fintype (Legal (TurnRead.base P V k))]

local notation "pick" => TurnRead.pick P V k
local notation "cols" => entries (K := K) id X project
local notation "out" => values B project

omit [Fintype A] [Fintype Z] [Nonempty I] in
theorem picked_scores (hk : K ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (ω : AcceptedWord P)
    (hm : ∀ c, 0 ≤ ∑ i, ShiftRows.weights V.H ω i *
      ((X c).read.value (pick hε hε' (ω,i)) : ℝ))
    (v : Z → ℝ) (hv : ∀ z, ∑ i, ShiftRows.weights V.H ω i *
      ((B z).read.value (pick hε hε' (ω,i)) : ℝ) = v z) :
    (letters ω.val,v) ∈ region cols out := by
  let f (i : Fin (2^V.H)) : Legal (TurnRead.base P V k) :=
    ⟨pick hε hε' (ω,i),(TurnRead.exact P V k hε hε' ω.property i).choose_spec.1⟩
  refine hit_scores cols out f _ _ _ (ShiftRows.normal V.H ω) ?_ ?_ hv
  · rintro (c|⟨t,h,j⟩)
    · exact hm c
    exact shift_nonneg P V k hε hε' t h.val hk (Nat.le_of_lt_succ h.isLt) ω j
  intro i j
  change ((letter j).value (pick hε hε' (ω,i)) : ℝ) = _
  rw [letter,emissions_value,← (TurnRead.exact P V k hε hε' ω.property i).choose_spec.2.1 j,
    Decorated.total_indicator]
  congr 1
  unfold Ordinary.indicator
  apply congrArg Ordinary.emit
  funext l a
  by_cases h : l = j.1 ∧ a = j.2 <;> simp [h]

end Grammar
end IntervalSums.Signed.Gram
