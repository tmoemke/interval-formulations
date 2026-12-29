/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowShorten

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Symmetrization for independent, possibly nonidentical records

Each slot has its own finite probability law. Adaptively chosen
continuations are allowed, even if the sampler includes extra randomness.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Law
variable {I X : Type} [Fintype I] [DecidableEq I] (w : I → Law X)

def independent : Law (I → X) :=
  ⟨(i : I) → (w i).Ω, inferInstance, fun z => ∏ i, (w i).weight (z i),
    fun _ => prod_nonneg (fun _ _ => (w _).nonneg _), fun z i => (w i).draw (z i)⟩

theorem independent_prod (f : I → X → ℝ) :
    (independent w).avg (fun z => ∏ i, f i (z i)) = ∏ i, (w i).avg (f i) := by
  let g := fun i x => (w i).weight x * f i ((w i).draw x)
  exact (sum_congr rfl fun z _ => (prod_mul_distrib (f := fun i => (w i).weight (z i))
    (g := fun i => f i ((w i).draw (z i)))).symm).trans (Fintype.prod_sum g).symm

theorem independent_normal (hw : ∀ i, (w i).Normal) : (independent w).Normal := by
  simpa only [Law.Normal, prod_const_one, Law.avg_const _ (hw _)] using
    independent_prod w (fun _ _ => 1)

theorem independent_marginal (hw : ∀ i, (w i).Normal) (i : I) (f : X → ℝ) :
    (independent w).avg (fun z => f (z i)) = (w i).avg f := by
  let g (j : I) (x : X) := if j = i then f x else 1
  have he (j) : (w j).avg (g j) = if j = i then (w i).avg f else 1 := by
    by_cases h : j = i
    · simp [g,h]
    · simp [g,h,Law.avg_const _ (hw j)]
  have H := independent_prod w g
  simp only [he, prod_ite_eq', mem_univ, if_true] at H
  simpa [g] using H

theorem independent_mean (hw : ∀ i, (w i).Normal) (f : X → ℝ) :
    (independent w).avg (fun z => (uniform I).avg (fun i => f (z i))) =
      (uniform I).avg (fun i => (w i).avg f) := by
  rw [avg_comm]
  simp only [independent_marginal w hw]

end Law

namespace Sample
variable {I X G A : Type} [Fintype I] [DecidableEq I]

private def swapSeeds (w : I → Law X) (σ : I → Bool)
    (x : ((i : I) → (w i).Ω) × ((i : I) → (w i).Ω)) :=
  ((fun i => if σ i then x.2 i else x.1 i), (fun i => if σ i then x.1 i else x.2 i))

omit [Fintype I] [DecidableEq I] in
private theorem swapSeeds_twice (w : I → Law X) (σ : I → Bool) :
    Function.Involutive (swapSeeds w σ) := by
  intro x
  ext i <;> simp only [swapSeeds] <;> split_ifs <;> rfl

theorem independent_swap (w : I → Law X) (σ : I → Bool) (f : (I → X × X) → ℝ) :
    let L := Law.independent w
    L.avg (fun u => L.avg (fun v => f (exchange σ (pairLists u v)))) =
      L.avg (fun u => L.avg (fun v => f (pairLists u v))) := by
  let L := Law.independent w
  let e : Equiv.Perm (L.Ω × L.Ω) :=
    ⟨swapSeeds w σ, swapSeeds w σ, swapSeeds_twice w σ, swapSeeds_twice w σ⟩
  let z := fun x : L.Ω × L.Ω => pairLists (L.draw x.1) (L.draw x.2)
  have hz (x) : exchange σ (z x) = z (e x) := by
    funext i
    simp only [exchange, z, pairLists, L, Law.independent, e, Equiv.coe_fn_mk, swapSeeds]
    split_ifs <;> rfl
  have hw (x : L.Ω × L.Ω) : L.weight x.1 * L.weight x.2 =
      L.weight (e x).1 * L.weight (e x).2 := by
    simp only [L, Law.independent, e, Equiv.coe_fn_mk, swapSeeds]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    split_ifs <;> first | rfl | exact mul_comm _ _
  dsimp only
  rw [← Law.pair_avg (Law.independent w) (Law.independent w) pairLists
      (fun x => f (exchange σ x)), ← Law.pair_avg (Law.independent w) (Law.independent w) pairLists f]
  exact Fintype.sum_equiv e _ _ fun x => congrArg₂ (· * ·) (hw x) (congrArg f (hz x))

variable [Fintype G] [Nonempty G] {F : G → X → ℝ} {R : ℝ}

theorem independent_estimate (hR : Complexity F I R)
    (L : Law A) (hn : L.Normal) (w : I → Law X) (hw : ∀ i, (w i).Normal)
    (z : A → I → X) (hz : ∀ f, L.avg (fun a => f (z a)) = (Law.independent w).avg f)
    (choose : A → G) :
    L.avg (fun a => |(Law.uniform I).avg (fun i => F (choose a) (z a i)) -
      (Law.uniform I).avg (fun i => (w i).avg (F (choose a)))|) ≤ 2 * R := by
  let P := Law.independent w
  have hp : P.Normal := Law.independent_normal w hw
  let Q := L.pair P Prod.mk
  have hq : Q.Normal := by
    unfold Q
    rw [Law.Normal, Law.pair_avg, P.avg_const hp]
    exact hn
  let pairs := fun x : A × (I → X) => pairLists (z x.1) x.2
  have hi : SwapInvariant Q pairs := by
    intro σ f
    simp only [Q, Law.pair_avg, pairs]
    rw [hz (fun u => P.avg (fun v => f (exchange σ (pairLists u v)))),
      hz (fun u => P.avg (fun v => f (pairLists u v)))]
    exact independent_swap w σ f
  apply le_trans _ (symmetrize hR Q hq pairs hi (fun x => choose x.1))
  unfold Q
  rw [Law.pair_avg]
  apply L.avg_mono
  intro i _
  apply le_trans _ (P.abs_avg_le _)
  simp only [pairs, gap, pairLists, Law.avg_sub, P.avg_const hp]
  rw [Law.independent_mean w hw]

end Sample
end
end IntervalSums.Flow
