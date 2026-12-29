/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTree
public import IntervalSums.PacketEstimateHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rounding signed mixtures of legal derivations

The forward hypothesis only asks for a feasible projection with the
letters of each accepted word. This allows signed slack coordinates to
become nonnegative after mixing the exact shifts. The score approximation
in both directions then follows from a single rounding estimate.
-/
namespace IntervalSums.Signed.Gram
open Finset Classical Mixed
open scoped Pointwise

variable {n : ℕ} {S A I Z C Ω : Type} [Fintype Ω] (M : Ω → C → ℝ)
    (Y : Ω → axes n A Z → ℝ)

theorem convex : Convex ℝ (region M Y) := by
  rintro ⟨e,v⟩ ⟨s,hs,hn,he⟩ ⟨f,u⟩ ⟨t,ht,ho,hf⟩ a b ha hb hab
  refine ⟨fun ω => a * s ω + b * t ω,?_,?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hs,ht,mul_one,mul_one,hab]
  · intro c
    simp only [table,eval,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg ha (hn c)) (mul_nonneg hb (ho c))
  funext j
  have hh : table (fun ω => a * s ω + b * t ω) Y j =
      a * table s Y j + b * table t Y j := by
    simp only [table,eval,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [hh,he,hf]
  cases j <;> rfl


theorem hit {J : Type} [Fintype J] (x : J → Ω) (w : J → ℝ)
    (e : Fin n × A → ℝ) (hw : ∑ j, w j = 1)
    (hm : ∀ c, 0 ≤ ∑ j, w j * M (x j) c)
    (he : ∀ j i, Y (x j) (.inl i) = e i) :
    ∃ y, (e,y) ∈ region M Y := by
  let p (ω : Ω) := ∑ j, if x j = ω then w j else 0
  have hp (f : Ω → ℝ) : eval p f = ∑ j, w j * f (x j) := by
    simp only [eval,p,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  refine ⟨fun z => table p Y (.inr z),p,?_,?_,?_⟩
  · simpa [eval,hw] using hp (fun _ => 1)
  · intro c
    rw [table,hp]
    exact hm c
  funext i
  cases i with
  | inl i =>
    rw [table,hp]
    simp only [he,← sum_mul,hw,one_mul]
    rfl
  | inr => rfl

variable [Fintype A] [Fintype Z] [Fintype I] [Nonempty I]
    (P : Instance n A S I Z) (p : Exponent) {μ : I → ℝ} {ε : ℝ}

def Rounds (μ : I → ℝ) (ε : ℝ) : Prop :=
  ∀ s : Ω → ℝ, (∑ ω, s ω) = 1 → Positive s M → ∀ w : Z → ℝ,
    ∃ u : Z → ℝ, (fun i => table s Y (.inl i),u) ∈ jointHull P ∧
      ∑ z, w z * table s Y (.inr z) ≤ (∑ z, w z * u z) +
        ε * dual (fun z => (P.addr z).index) μ p w


theorem outside (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hr : Rounds M Y P p μ ε) :
    Covers (fun z => (P.addr z).index) μ p ε (region M Y) (jointHull P) := by
  rintro e v ⟨s,ht,hn,hy⟩
  have hall := hr s ht hn
  rw [hy] at hall
  change ∀ w : Z → ℝ, ∃ u : Z → ℝ, (e,u) ∈ jointHull P ∧
    ∑ z, w z * v z ≤ (∑ z, w z * u z) + ε * dual (fun z => (P.addr z).index) μ p w at hall
  obtain ⟨u,hu,_⟩ := hall 0
  have hc := jointHull_compact P
  have hx : (jointHull P).Nonempty := ⟨_,hu⟩
  have h : Covers (fun d => (P.addr d).index) μ p ε {(e,v)} (jointHull P) := by
    apply (covers_iff_support_le hμ hs he isCompact_singleton
      (Set.singleton_nonempty _) hc hx (convex_convexHull ℝ _)).mpr
    intro c w
    obtain ⟨v',hv',hcost⟩ := hall w
    have hu' := (support_greatest hc hx c w).2 ⟨_,hv',rfl⟩
    rw [support,Set.image_singleton,csSup_singleton]
    exact (add_le_add_right hcost _).trans (by rw [← add_assoc]; exact add_le_add_left hu' _)
  exact h e v rfl


theorem of_rounds (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hi : ∀ ω : AcceptedWord P, ∃ y, (letters ω.val,y) ∈ region M Y)
    (hr : Rounds M Y P p μ ε) :
    Approx (fun z => (P.addr z).index) μ p ε (jointHull P) (region M Y) := by
  have ho := outside M Y P p hμ hs he hr
  refine ⟨?_,ho⟩
  rw [covers_iff_subset]
  apply convexHull_min _ ((convex M Y).add
    ((convex_singleton _).prod (primal_ball_convex _ p hμ ε)))
  rintro _ ⟨ω,rfl⟩
  obtain ⟨y,hy⟩ := hi ω
  obtain ⟨u,hu,h⟩ := ho _ _ hy
  rw [Upper.NamedKey.Program.letter_extreme P _ hu] at h
  have ha := primal_smul (fun z => (P.addr z).index) p hμ (-1) (y - P.value ω.val)
  simp only [neg_smul,one_smul,neg_sub,abs_neg,abs_one,one_mul] at ha
  exact Set.mem_add.mpr ⟨(letters ω.val,y),hy,(0,P.value ω.val - y),
    ⟨rfl,ha.trans_le h⟩,by simp [features]⟩

end IntervalSums.Signed.Gram
