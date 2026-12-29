/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The inside estimate follows from the outside estimate

The letter coordinates of a fixed word are extreme. Every convex
combination preserving those coordinates gives its exact score vector.
Thus the signed rounding argument also certifies the truthful outputs.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Signed Mixed
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e H : ℕ} {S A I D J : Type} [Fintype A] [Fintype D]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)

omit [Fintype D] in
theorem letter_extreme (x : Word n A) {u : D → ℝ}
    (hu : (letters x,u) ∈ jointHull X) : u = X.value x := by
  rw [jointHull,← Lift.simplex_proj] at hu
  obtain ⟨p,hp,he⟩ := hu
  have hzero (y : AcceptedWord X) (hy : y.val ≠ x) : p y = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    let j := (i,y.val i)
    have h := congrArg (fun z => z.1 j) he
    change (Lift.mean p (features X)).1 j = letters x j at h
    simp only [Lift.mean,features,Prod.fst_sum,Prod.smul_fst] at h
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply,
      smul_eq_mul] at h
    have hu := single_le_sum (f := fun z => p z * letters z.val j)
      (fun z _ => mul_nonneg (hp.nonneg _) (by unfold letters; split <;> norm_num)) (mem_univ y)
    rw [h] at hu
    exact le_antisymm (by simpa [j,letters,Ne.symm hi] using hu) (hp.nonneg _)
  funext d
  have hh : ∑ y, p y * X.value y.val d = u d := by
    rw [← Lift.mean_eval p (fun y => letters y.val) (fun y => X.value y.val)]
    exact congrArg (fun z => z.2 d) he
  rw [← hh]
  refine Eq.trans (sum_congr rfl fun y _ => show p y * X.value y.val d = p y * X.value x d from ?_) ?_
  · by_cases hy : y.val = x
    · rw [hy]
    rw [hzero y hy,zero_mul,zero_mul]
  rw [← sum_mul,hp.total,one_mul]

variable [Fintype I] [Nonempty I] {μ : I → ℝ} (p : Exponent) {ε : ℝ}

theorem of_rounds {C : Type} (N : AcceptedWord X → C → ℝ) (Y : AcceptedWord X → D → ℝ)
    (p : Exponent) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hn : ∀ ω c, 0 ≤ N ω c) (hr : Rounds X N Y p μ ε) :
    Approx (fun d => (X.addr d).index) μ p ε (jointHull X) (region X N Y) := by
  have ho := outside X N Y p hμ hs he hr
  refine ⟨inside X N Y p hμ hn ?_,ho⟩
  intro ω
  obtain ⟨u,hu,h⟩ := ho (letters ω.val) (Y ω) (of_point N (outputs X Y) ω (hn ω))
  rw [letter_extreme X _ hu] at h
  have ha := primal_smul (fun d => (X.addr d).index) p hμ (-1) (Y ω - X.value ω.val)
  simp only [neg_smul,one_smul,neg_sub,abs_neg,abs_one,one_mul] at ha
  exact ha.trans_le h

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

theorem approximation_of_estimate (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hl : ∀ w : D → ℝ, ∃ (L : Plan X B) (u v : ℝ), L.Estimate X B a h Y w u v ∧
      u+v ≤ ε * dual (fun d => (X.addr d).index) μ p w) :
    Approx (fun d => (X.addr d).index) μ p ε (jointHull X) (region X (records X B a h) Y) := by
  refine of_rounds X _ _ p hμ hs he (nonneg X B a h) ?_
  intro s ht hp w
  obtain ⟨L,u,v,⟨hf,hg⟩,hb⟩ := hl w
  obtain ⟨y,hx,hy'⟩ := round_of_sample X _ (L.sample X B a h) L.separated s ht hp w
    L.emit L.decode L.accepted L.letter (L.emission X B) L.score u v hf (hg s ht hp)
  exact ⟨y,hx,hy'.trans (add_le_add_right hb _)⟩

end
end IntervalSums.Upper.NamedKey.Program
