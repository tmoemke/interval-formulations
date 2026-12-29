/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingIndependent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying distinct child slots

A separate random injection into each child list makes even repeated
choices of the same child use distinct slots. The copied records have the
parent product law. In the other direction, with the outgoing lists fixed,
the expected copied score equals the weighted mean of their scores.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section
open Classical

namespace Law
variable {X Y I J : Type}

def bind (L : Law X) (K : X → Law Y) :=
  mix L.weight L.nonneg (fun i => K (L.draw i))

@[simp] theorem bind_avg (L : Law X) (K : X → Law Y) (f : Y → ℝ) :
    (L.bind K).avg f = L.avg (fun x => (K x).avg f) :=
  mix_avg _ _ _ _

theorem bind_normal {L : Law X} {K : X → Law Y}
    (hL : L.Normal) (hK : ∀ x, (K x).Normal) : (L.bind K).Normal := by
  rw [Normal, bind_avg]
  simp only [show ∀ x, (K x).avg (fun _ => 1) = 1 from hK]
  exact hL

theorem pair_normal {L : Law X} {R : Law Y} {Z : Type} (f : X → Y → Z)
    (hL : L.Normal) (hR : R.Normal) : (L.pair R f).Normal := by
  rw [Normal, pair_avg, R.avg_const hR]
  exact hL

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Joint product tests characterize the law on a finite alphabet. -/
theorem eq_independent [Fintype X] (L : Law (I → X)) (w : I → Law X)
    (h : ∀ f : I → X → ℝ, L.avg (fun z => ∏ i, f i (z i)) = ∏ i, (w i).avg (f i))
    (g : (I → X) → ℝ) : L.avg g = (independent w).avg g := by
  let d (u : I → X) (i : I) (x : X) : ℝ := if x = u i then 1 else 0
  have he (u z : I → X) : (∏ i, d u i (z i)) = if z = u then 1 else 0 := by
    by_cases hz : z = u
    · simp [hz, d]
    rw [if_neg hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact prod_eq_zero (mem_univ i) (by simp [d,hi])
  have hg (z : I → X) : g z = ∑ u, g u * ∏ i, d u i (z i) := by
    simp [he, mul_ite]
  have H (P : Law (I → X)) :
      P.avg g = ∑ u, g u * P.avg (fun z => ∏ i, d u i (z i)) := by
    rw [← P.avg_weighted_sum]
    exact P.avg_congr fun _ _ => hg _
  rw [H L,H (independent w)]
  exact sum_congr rfl fun u _ => congrArg (g u * ·)
    ((h (d u)).trans (independent_prod w (d u)).symm)

theorem independent_select (w : J → Law X) (hw : ∀ j, (w j).Normal) (e : I ↪ J)
    (f : I → X → ℝ) :
    (independent w).avg (fun z => ∏ i, f i (z (e i))) = ∏ i, (w (e i)).avg (f i) := by
  let g (j : J) (x : X) := ∏ i, if e i = j then f i x else 1
  have he (z : J → X) : (∏ i, f i (z (e i))) = ∏ j, g j (z j) := by
    unfold g
    rw [prod_comm (s := (univ : Finset J))]
    simp
  have hg (j : J) : (w j).avg (g j) =
      ∏ i, if e i = j then (w j).avg (f i) else 1 := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      simp [g, e.injective.eq_iff]
    · push Not at hj
      simp [g, hj, Law.avg_const _ (hw j)]
  simp only [he, independent_prod, hg]
  rw [prod_comm]
  simp

end Law

namespace Sample
variable {B X I C : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (J : B → Type) [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]

def pickSlots (names : I → B) (slots : (b : B) → (I ↪ J b)) : I ↪ (Σ b, J b) where
  toFun i := ⟨names i, slots (names i) i⟩
  inj' := by
    intro i j h
    have he := congrArg Sigma.fst h
    change names i = names j at he
    dsimp only at h
    rw [he] at h
    exact (slots _).injective (eq_of_heq (Sigma.mk.inj h).2)

def selections (I : Type) [Fintype I] [DecidableEq I] (ρ : Law B) :=
  (ρ.iid I).pair (Law.uniform ((b : B) → (I ↪ J b))) (pickSlots J)

def children (w : B → Law X) := Law.independent (fun s : Σ b, J b => w s.1)

variable [∀ b, Nonempty (I ↪ J b)]

omit [∀ b, DecidableEq (J b)] in
theorem selections_normal {ρ : Law B} (hρ : ρ.Normal) : (selections J I ρ).Normal :=
  Law.pair_normal _ (ρ.iid_normal hρ) (Law.uniform_normal _)

theorem copied_product [Fintype X] (ρ : Law B) (w : B → Law X)
    (hw : ∀ b, (w b).Normal) (g : (I → X) → ℝ) :
    (selections J I ρ).avg (fun e => (children J w).avg (fun z => g (z ∘ e))) =
      ((ρ.bind w).iid I).avg g := by
  let P := (selections J I ρ).pair (children J w) (fun e z => z ∘ e)
  rw [← Law.pair_avg (selections J I ρ) (children J w) (fun e z => z ∘ e) g]
  apply Law.eq_independent P (fun _ => ρ.bind w)
  intro f
  simp only [P, selections, children, Law.pair_avg, Function.comp_apply,
    Law.independent_select (fun s : Σ b, J b => w s.1) (fun _ => hw _), pickSlots,
    Function.Embedding.coeFn_mk, Law.avg_const _ (Law.uniform_normal _)]
  exact (Law.independent_prod (fun _ => ρ) (fun i b => (w b).avg (f i))).trans
    (by simp only [Law.bind_avg])

omit [∀ b, DecidableEq (J b)] in
theorem uniform_pi_marginal [∀ b, Nonempty (J b)] (b : B) (f : J b → ℝ) :
    (Law.uniform ((a : B) → J a)).avg (fun p => f (p b)) = (Law.uniform (J b)).avg f := by
  let g (a : B) (x : J a) := if he : a = b then f (he ▸ x) else 1
  let h (a : B) (x : J a) := (Fintype.card (J a) : ℝ)⁻¹ * g a x
  have H (a : B) : ∑ x, h a x = if a = b then (Law.uniform (J b)).avg f else 1 := by
    by_cases he : a = b
    · subst a
      simp [h,g,Law.uniform_avg,mul_sum]
    · have hp : (Fintype.card (J a) : ℝ) ≠ 0 := by positivity
      simp [h,g,he,hp]
  have hg (p : (a : B) → J a) : ∏ a, g a (p a) = f (p b) := by
    rw [prod_eq_single b]
    · simp [g]
    · exact fun a _ ha => by simp [g,ha]
    · simp
  have he := Fintype.prod_sum h
  simp only [H, prod_ite_eq', mem_univ, if_true] at he
  rw [he, Law.uniform_avg, Fintype.card_pi, mul_sum]
  apply sum_congr rfl
  intro p _
  simp [h,prod_mul_distrib,hg]

omit [∀ b, DecidableEq (J b)] in
theorem selections_marginal {ρ : Law B} (hρ : ρ.Normal) (i : I) (f : (Σ b, J b) → ℝ) :
    (selections J I ρ).avg (fun e => f (e i)) =
      ρ.avg (fun b => (Law.uniform (J b)).avg (fun j => f ⟨b,j⟩)) := by
  have he (n : I → B) :
      (Law.uniform ((b : B) → I ↪ J b)).avg (fun e => f (pickSlots J n e i)) =
      (Law.uniform (J (n i))).avg (fun j => f ⟨n i,j⟩) := by
    exact (uniform_pi_marginal (fun b => I ↪ J b) (n i) (fun d => f ⟨n i,d i⟩)).trans
      (Law.embedding_marginal i (fun j => f ⟨n i,j⟩))
  rw [selections, Law.pair_avg]
  simp only [he]
  exact ρ.iid_marginal hρ i (fun b => (Law.uniform (J b)).avg (fun j => f ⟨b,j⟩))

omit [∀ b, DecidableEq (J b)] in
theorem copied_score [Nonempty I] {ρ : Law B} (hρ : ρ.Normal) (f : (Σ b, J b) → ℝ) :
    (selections J I ρ).avg (fun e => (Law.uniform I).avg (fun i => f (e i))) =
      ρ.avg (fun b => (Law.uniform (J b)).avg (fun j => f ⟨b,j⟩)) := by
  rw [Law.avg_comm]
  simp only [selections_marginal J hρ _ f]
  exact (Law.uniform I).avg_const (Law.uniform_normal I) _

/-- Fill the rest of the parent list independently, including an empty
remainder when all slots are copied. -/
theorem parent_product [Fintype X] [Fintype C] [DecidableEq C] (ρ : Law B)
    (w : B → Law X) (hw : ∀ b, (w b).Normal) (g : (I ⊕ C → X) → ℝ) :
    (selections J I ρ).avg (fun e => (children J w).avg (fun z =>
      ((ρ.bind w).iid C).avg (fun y => g (Sum.elim (z ∘ e) y)))) =
      ((ρ.bind w).iid (I ⊕ C)).avg g := by
  rw [copied_product J ρ w hw (fun x => ((ρ.bind w).iid C).avg
    (fun y => g (Sum.elim x y)))]
  let L := ρ.bind w
  rw [← Law.pair_avg (L.iid I) (L.iid C) Sum.elim g]
  apply Law.eq_independent _ (fun _ => L)
  intro f
  simp only [Law.pair_avg, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Law.avg_scale]
  rw [show ∀ {A : Type} (P : Law A) (v : A → ℝ) (b : ℝ),
      P.avg (fun x => v x * b) = P.avg v * b from by
        intro A P v b; simp only [Law.avg, sum_mul, mul_assoc]]
  exact congrArg₂ (· * ·) (Law.independent_prod (fun _ => L) (fun i => f (.inl i)))
    (Law.independent_prod (fun _ => L) (fun i => f (.inr i)))

end Sample
end
end IntervalSums.Flow
