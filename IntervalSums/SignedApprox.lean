/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedRecords
public import IntervalSums.WordObjectives

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A criterion for a common formulation

The records are fixed before the objective is known. Each accepted word
specifies their values and one reported score vector. To prove the outer
inclusion one may round a signed representation separately for every
objective. Separation then gives a single nearby point with exactly the
same letter marginals. No compactness of the record polyhedron is needed.
-/
namespace IntervalSums.Signed
open Finset Classical Mixed
open scoped Pointwise
noncomputable section

variable {n : ℕ} {S A I D C : Type} [Fintype A] [Fintype I] [Nonempty I] [Fintype D]
    (P : Instance n A S I D) (M : AcceptedWord P → C → ℝ)
    (Y : AcceptedWord P → D → ℝ) {μ : I → ℝ} (p : Exponent) {ε : ℝ}

abbrev axes (n : ℕ) (A D : Type) := (Fin n × A) ⊕ D

def outputs (ω : AcceptedWord P) : axes n A D → ℝ :=
  Sum.elim (letters ω.val) (Y ω)

def region : Set (((Fin n × A) → ℝ) × (D → ℝ)) :=
  {z | projects M (outputs P Y) (Sum.elim z.1 z.2)}

omit [Fintype I] [Nonempty I] in
theorem lp [Fintype C] :
    ∃ row : Fields C (axes n A D) → Fields C (axes n A D) → ℝ,
      ∀ e v, (e,v) ∈ region P M Y ↔ ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w (Sum.elim e v) j * row i j = 0 := by
  obtain ⟨row,h⟩ := formulation M (outputs P Y)
  exact ⟨row,fun e v => h (Sum.elim e v)⟩

omit [Fintype I] [Nonempty I] [Fintype D] in
theorem region_convex : Convex ℝ (region P M Y) := by
  rintro ⟨e,v⟩ ⟨s,hs,hn,he⟩ ⟨f,u⟩ ⟨t,ht,ho,hf⟩ a b ha hb hab
  refine ⟨fun ω => a * s ω + b * t ω,?_,?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hs,ht,mul_one,mul_one,hab]
  · intro c
    simp only [table,eval,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg ha (hn c)) (mul_nonneg hb (ho c))
  funext j
  have hh : table (fun ω => a * s ω + b * t ω) (outputs P Y) j =
      a * table s (outputs P Y) j + b * table t (outputs P Y) j := by
    simp only [table,eval,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [hh,he,hf]
  cases j <;> rfl

theorem inside (hμ : ∀ i, 0 < μ i) (hn : ∀ ω c, 0 ≤ M ω c)
    (hy : ∀ ω, primal (fun d => (P.addr d).index) μ p (P.value ω.val - Y ω) ≤ ε) :
    Covers (fun d => (P.addr d).index) μ p ε (jointHull P) (region P M Y) := by
  rw [covers_iff_subset]
  apply convexHull_min _ ((region_convex P M Y).add
    ((convex_singleton _).prod (primal_ball_convex _ p hμ ε)))
  rintro _ ⟨ω,rfl⟩
  exact Set.mem_add.mpr ⟨(letters ω.val,Y ω),of_point M (outputs P Y) ω (hn ω),
    (0,P.value ω.val - Y ω),⟨rfl,hy ω⟩,by simp [features]⟩

/-- The selected word distribution may depend on the objective. -/
def Rounds (μ : I → ℝ) (ε : ℝ) : Prop :=
  ∀ s : AcceptedWord P → ℝ, (∑ ω, s ω) = 1 → Positive s M → ∀ w : D → ℝ,
    ∃ u : D → ℝ, (table s (fun ω => letters ω.val),u) ∈ jointHull P ∧
      ∑ d, w d * table s Y d ≤ (∑ d, w d * u d) +
        ε * dual (fun d => (P.addr d).index) μ p w

theorem outside (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (h : Rounds P M Y p μ ε) :
    Covers (fun d => (P.addr d).index) μ p ε (region P M Y) (jointHull P) := by
  rintro e v ⟨s,ht,hn,he⟩
  have he₁ : table s (fun ω => letters ω.val) = e := funext fun j => congrFun he (.inl j)
  have he₂ : table s Y = v := funext fun d => congrFun he (.inr d)
  have hall := h s ht hn
  rw [he₁,he₂] at hall
  obtain ⟨u,hu,_⟩ := hall 0
  have hc := jointHull_compact P
  have hx : (jointHull P).Nonempty := ⟨_,hu⟩
  have hs : Covers (fun d => (P.addr d).index) μ p ε {(e,v)} (jointHull P) := by
    apply (covers_iff_support_le hμ hsum hε isCompact_singleton
      (Set.singleton_nonempty _) hc hx (convex_convexHull ℝ _)).mpr
    intro c w
    obtain ⟨v',hv',hcost⟩ := hall w
    have hu' := (support_greatest hc hx c w).2 ⟨_,hv',rfl⟩
    rw [support,Set.image_singleton,csSup_singleton]
    exact (add_le_add_right hcost _).trans (by rw [← add_assoc]; exact add_le_add_left hu' _)
  exact hs e v rfl

theorem approximation (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (hn : ∀ ω c, 0 ≤ M ω c)
    (hy : ∀ ω, primal (fun d => (P.addr d).index) μ p (P.value ω.val - Y ω) ≤ ε)
    (h : Rounds P M Y p μ ε) :
    Approx (fun d => (P.addr d).index) μ p ε (jointHull P) (region P M Y) :=
  ⟨inside P M Y p hμ hn hy,outside P M Y p hμ hsum hε h⟩

end
end IntervalSums.Signed
