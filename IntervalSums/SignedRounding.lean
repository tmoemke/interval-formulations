/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedSampling
public import IntervalSums.SignedApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a sampled tree to the two inclusions

For an objective, compare its reported score with an additive terminal
score. The first error is tested on signed record combinations. The
second error is tested under the canonical sampler on the enlarged
flow. The word read from that sampler has exactly the required letter
marginals, even though its distribution can depend on the objective.
-/
namespace IntervalSums.Signed
open Classical Finset Flow Flow.System Mixed
noncomputable section

variable {n : ℕ} {S A I D C T U : Type} [Fintype D]
    (P : Instance n A S I D)

omit [Fintype D] in
theorem hull_of_law (K : Law (Word n A)) (hn : K.Normal) (hs : K.Supports P.Accepted) :
    ((fun i => K.avg fun x => letters x i),fun d => K.avg fun x => P.value x d) ∈ jointHull P := by
  let v (i : K.Ω) := (letters (K.draw i),P.value (K.draw i))
  have he : ∑ i, K.weight i • v i =
      ((fun i => K.avg fun x => letters x i),fun d => K.avg fun x => P.value x d) := by
    ext j <;> simp [v,Law.avg,Prod.fst_sum,Prod.snd_sum,sum_apply]
  rw [← he]
  let B := univ.filter (fun i => 0 < K.weight i)
  have reduce {E : Type} [AddCommMonoid E] [Module ℝ E] (g : K.Ω → E) :
      ∑ i, K.weight i • g i = ∑ i ∈ B, K.weight i • g i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases (K.nonneg i).eq_or_lt with h|h
    · simp [← h]
    rw [if_pos h]
  have ht := reduce (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one] at ht
  rw [reduce]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => K.nonneg i)
    (ht.symm.trans (by simpa [Law.Normal,Law.avg] using hn))
  intro i hi
  exact subset_convexHull ℝ _ ⟨⟨K.draw i,hs i (mem_filter.mp hi).2⟩,rfl⟩

variable [Fintype A] [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {M : AcceptedWord P → C → ℝ} {Y : AcceptedWord P → D → ℝ}
    {H : System U T} (L : AcceptedWord P → Law (Flow.Tree T))
    (h : Sample M L H) (hr : H.RootsSeparate) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1) (hp : Positive s M)

def sampler := signed_feasible_of_separate s L hr ht h.normal h.support (h.nonneg hp)

theorem round_of_sample (w : D → ℝ) (emit : (Fin n × A) → T → ℝ)
    (decode : Flow.Tree T → Word n A)
    (hd : ∀ x, H.Accepted x → P.Accepted (decode x))
    (hm : ∀ x, H.Accepted x → ∀ i, x.total (emit i) = letters (decode x) i)
    (he : ∀ ω i, (L ω).avg (Flow.Tree.total (emit i)) = letters ω.val i)
    (score : T → ℝ) (a b : ℝ)
    (first : Observable M (fun ω => (L ω).avg (Flow.Tree.total score) + a -
      ∑ d, w d * Y ω d))
    (second : let K := (sampler P L h hr s ht hp).law
              K.avg (Flow.Tree.total score) ≤
                K.avg (fun x => ∑ d, w d * P.value (decode x) d) + b) :
    ∃ u : D → ℝ, (table s (fun ω => letters ω.val),u) ∈ jointHull P ∧
      ∑ d, w d * table s Y d ≤ (∑ d, w d * u d) + (a+b) := by
  let k := sampler P L h hr s ht hp
  let K := k.law
  have eq (f : T → ℝ) :
      K.avg (Flow.Tree.total f) = eval s (fun ω => (L ω).avg (Flow.Tree.total f)) :=
    (k.avg_total f).trans (signed_total s L f)
  have hn : (K.map decode).Normal := by
    simpa [Law.Normal] using k.normal
  have hx := hull_of_law P (K.map decode) hn (fun i hi => hd _ (k.supports i hi))
  have hy : (fun i => (K.map decode).avg fun x => letters x i) =
      table s (fun ω => letters ω.val) := by
    funext i
    change K.avg (fun x => letters (decode x) i) = _
    rw [K.avg_congr (g := Flow.Tree.total (emit i))
      (fun j hj => (hm _ (k.supports j hj) i).symm),eq]
    simp only [he,table]
  rw [hy] at hx
  refine ⟨_,hx,?_⟩
  have h₁ := first s hp
  simp only [eval,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,ht,one_mul] at h₁
  rw [sub_nonneg] at h₁
  have h₂ : eval s (fun ω => (L ω).avg (Flow.Tree.total score)) ≤
      (∑ d, w d * (K.map decode).avg (fun x => P.value x d)) + b := by
    rw [← eq]
    refine second.trans_eq ?_
    congr 1
    simp only [Law.avg,Law.map,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h₃ : ∑ d, w d * table s Y d = eval s (fun ω => ∑ d, w d * Y ω d) := by
    simp only [table,eval,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [h₃]
  exact h₁.trans ((add_le_add_left h₂ a).trans_eq (by ring))

end
end IntervalSums.Signed
