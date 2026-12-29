/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joint payoffs from observable events

Different occurrences of a source can share a truthful value. The
record matrix therefore takes a product within each truthful word,
before any signed combination is formed. A product of observable
functions is observable on this matrix. The proof replaces one column
at a time and allows even empty column types.
-/
namespace IntervalSums.Signed.Observable
open Finset Classical
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I] {C L : I → Type}
    (M : ∀ i, Ω → C i → ℝ)

theorem product (f : I → Ω → ℝ) (h : ∀ i, Observable (M i) (f i)) :
    Observable (fun ω (c : ∀ i, C i) => ∏ i, M i ω (c i)) (fun ω => ∏ i, f i ω) := by
  intro p hp
  have step (s : Finset I) (g : I → Ω → ℝ)
      (hg : ∀ i ∈ s, Observable (M i) (g i))
      (hc : ∀ i ∉ s, ∃ d, g i = fun ω => M i ω d) :
      0 ≤ eval p (fun ω => ∏ i, g i ω) := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      choose c he using fun i => hc i (notMem_empty _)
      simpa only [table,he] using hp c
    | @insert i s hi ih =>
      let q := fun ω => p ω * ∏ j ∈ univ.erase i, g j ω
      have he (v : Ω → ℝ) :
          eval q v = eval p (fun ω => ∏ j, Function.update g i v j ω) := by
        apply sum_congr rfl
        intro ω _
        dsimp only
        rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, ← mul_assoc]
        exact congrArg (fun x => p ω * x * v ω)
          (prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
      have hq : Positive q (M i) := by
        intro d
        rw [table, he]
        apply ih
        · intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
          exact hg _ (mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            exact ⟨d,Function.update_self _ _ _⟩
          rw [Function.update_of_ne hji]
          exact hc _ (by simp [hji,hj])
      have hh := hg i (mem_insert_self _ _) q hq
      rwa [he,Function.update_eq_self] at hh
  exact step univ f (fun i _ => h i) (by simp)

variable [∀ i, Fintype (L i)]

/-- Expand an arbitrary payoff into joint point events. The coordinates
of the label vector need not be independent under the signed weights. -/
theorem joint (w : I → Ω → ℝ) (z : ∀ i, Ω → L i)
    (h : ∀ i (g : L i → ℝ), (∀ y, 0 ≤ g y) →
      Observable (M i) (fun ω => w i ω * g (z i ω)))
    (f : (∀ i, L i) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    Observable (fun ω (c : ∀ i, C i) => ∏ i, M i ω (c i))
      (fun ω => (∏ i, w i ω) * f (fun i => z i ω)) := by
  let v (y : ∀ i, L i) (i : I) (ω : Ω) :=
    w i ω * if z i ω = y i then (1:ℝ) else 0
  have hv (y : ∀ i, L i) (i : I) : Observable (M i) (v y i) :=
    h i (fun x => if x = y i then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl)
  have he (ω : Ω) : (∏ i, w i ω) * f (fun i => z i ω) =
      ∑ y, f y * ∏ i, v y i ω := by
    rw [sum_eq_single (fun i => z i ω)]
    · simp [v,mul_comm]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      rw [prod_eq_zero (mem_univ i) (by simp [v,Ne.symm hi]),mul_zero]
    · simp
  simp_rw [he]
  exact Observable.sum (fun y ω => f y * ∏ i, v y i ω) fun y =>
    (product M (v y) (hv y)).scale (hf y)

end
end IntervalSums.Signed.Observable
