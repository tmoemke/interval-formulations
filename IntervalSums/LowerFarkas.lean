/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerTransfer
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A slack decomposition for affine inequalities

We need equality on the feasible set only. Turn inequalities which are
tight everywhere into equations, and remove the remaining inequalities
one at a time. At each step the coefficient is the infimum of a ratio
over points where the selected slack is positive.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

variable {V I : Type} [Add V] [SMul ℝ V]

/-- Equations are represented by their joint affine solution set. -/
def AffineDomain (Z : Set V) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ (a b : ℝ), a+b = 1 → a • x + b • y ∈ Z

private theorem remove_one {f g : V → ℝ} (hf : Preserves f) (hg : Preserves g)
    {K : Set V} (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a+b = 1 → a • x + b • y ∈ K)
    (hpos : ∃ x ∈ K, 0 < f x) (h : ∀ x ∈ K, 0 ≤ f x → 0 ≤ g x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, 0 ≤ g x - c * f x := by
  let T : Set ℝ := {t | ∃ x ∈ K, 0 < f x ∧ t = g x / f x}
  have ht : T.Nonempty := by
    obtain ⟨x, hx, hp⟩ := hpos
    exact ⟨_,x,hx,hp,rfl⟩
  have hn : ∀ t ∈ T, (0:ℝ) ≤ t := by
    rintro _ ⟨x, hx, hp, rfl⟩
    exact div_nonneg (h x hx hp.le) hp.le
  refine ⟨sInf T, le_csInf ht hn, ?_⟩
  intro y hy
  apply sub_nonneg.mpr
  rcases lt_trichotomy (f y) 0 with hneg|hzero|hpos
  · apply (div_le_iff_of_neg hneg).mp
    apply le_csInf ht
    rintro _ ⟨x,hx,hp,rfl⟩
    have hd := sub_pos.mpr (hneg.trans hp)
    let a := -f y / (f x - f y)
    let b := f x / (f x - f y)
    have hsum : a + b = 1 := by
      unfold a b
      rw [← add_div, div_eq_iff hd.ne']
      ring
    have hm := hK x hx y hy a b (div_nonneg (neg_nonneg.mpr hneg.le) hd.le)
      (div_nonneg hp.le hd.le) hsum
    have hm' : f (a • x + b • y) = 0 := by
      rw [hf _ _ _ _ hsum]
      unfold a b
      field_simp
      ring
    have he := h _ hm hm'.ge
    rw [hg _ _ _ _ hsum] at he
    unfold a b at he
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd] at he
    rw [div_le_iff_of_neg hneg, div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  · rw [hzero, mul_zero]
    exact h y hy hzero.ge
  exact (le_div_iff₀ hpos).mp (csInf_le ⟨0, hn⟩ ⟨y,hy,hpos,rfl⟩)

private theorem constant_on_domain {Z : Set V} (hZ : AffineDomain Z) {g : V → ℝ}
    (hg : Preserves g) (h : ∀ x ∈ Z, 0 ≤ g x) {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) :
    g x = g y := by
  by_contra he
  let a := (g y + 1) / (g y - g x)
  have he' : a * (g y - g x) = g y + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  have hs : a + (1-a) = 1 := by ring
  have hn := h _ (hZ x hx y hy a _ hs)
  rw [hg _ _ _ _ hs] at hn
  linarith

private theorem decompose_strict {Z : Set V} (hZ : AffineDomain Z) (hne : Z.Nonempty)
    {f : I → V → ℝ} (hf : ∀ i, Preserves (f i)) (s : Finset I)
    (hpos : ∀ i ∈ s, ∃ x ∈ Z, 0 < f i x ∧ ∀ j ∈ s, 0 ≤ f j x)
    {g : V → ℝ} (hg : Preserves g) (h : ∀ x ∈ Z, (∀ j ∈ s, 0 ≤ f j x) → 0 ≤ g x) :
    ∃ (c : ℝ) (u : I → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ u i) ∧
      ∀ x ∈ Z, g x = c + ∑ i ∈ s, u i * f i x := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    obtain ⟨y, hy⟩ := hne
    have hn (x) (hx : x ∈ Z) := h x hx (by simp)
    exact ⟨g y, fun _ => 0, hn y hy, fun _ => le_rfl, fun _ hx =>
      by simpa using constant_on_domain hZ hg hn hx hy⟩
  | @insert i s hi ih =>
    let K := {x | x ∈ Z ∧ ∀ j ∈ s, 0 ≤ f j x}
    have hc : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
        a • x + b • y ∈ K := by
      intro x hx y hy a b ha hb he
      refine ⟨hZ x hx.1 y hy.1 a b he, ?_⟩
      intro j hj
      rw [hf j _ _ _ _ he]
      exact add_nonneg (mul_nonneg ha (hx.2 j hj)) (mul_nonneg hb (hy.2 j hj))
    have hp : ∃ x ∈ K, 0 < f i x := by
      obtain ⟨x,hx,he,hn⟩ := hpos i (mem_insert_self ..)
      exact ⟨x,⟨hx,fun j hj => hn j (mem_insert_of_mem hj)⟩,he⟩
    have hv (x) (hx : x ∈ K) (hp : 0 ≤ f i x) : 0 ≤ g x := by
      apply h x hx.1
      intro j hj
      rcases mem_insert.mp hj with rfl|hs
      · exact hp
      exact hx.2 j hs
    obtain ⟨t, ht, hbound⟩ := remove_one (hf i) hg hc hp hv
    have hp' : ∀ j ∈ s, ∃ x ∈ Z, 0 < f j x ∧ ∀ k ∈ s, 0 ≤ f k x := by
      intro j hj
      obtain ⟨x,hx,he,hn⟩ := hpos j (mem_insert_of_mem hj)
      exact ⟨x,hx,he,fun k hk => hn k (mem_insert_of_mem hk)⟩
    obtain ⟨c,u,hc',hu,he⟩ := ih hp' (hg.sub ((hf i).mul t))
      (fun x hx hm => hbound x ⟨hx,hm⟩)
    refine ⟨c,fun j => if j = i then t else u j,hc',?_,?_⟩
    · intro j
      dsimp only
      split
      · exact ht
      exact hu j
    intro x hx
    simp only [sum_insert hi, if_true]
    have eq : ∑ j ∈ s, (if j = i then t else u j) * f j x = ∑ j ∈ s, u j * f j x := by
      refine sum_congr rfl fun j hj => ?_
      rw [if_neg (show j ≠ i by rintro rfl; contradiction)]
    rw [eq]
    have e := he x hx
    linarith

/-- A lift with arbitrary equations, one inequality per member of `I`,
and an affine projection to `X`. Variables need not be bounded. -/
structure Formulation (V I X : Type) [Add V] [SMul ℝ V] [Add X] [SMul ℝ X] where
  equations : Set V
  domain : AffineDomain equations
  slack : I → V → ℝ
  affine : ∀ i, Preserves (slack i)
  report : V → X
  proj : ∀ x y (a b : ℝ), a+b = 1 → report (a • x + b • y) = a • report x + b • report y

namespace Formulation

variable {X : Type} [Add X] [SMul ℝ X] (L : Formulation V I X)

def feasible : Set V := {x | x ∈ L.equations ∧ ∀ i, 0 ≤ L.slack i x}

def image : Set X := L.report '' L.feasible

/-- Farkas' lemma in the form needed for factoring slack evaluations. -/
theorem decompose [Fintype I] (hne : L.feasible.Nonempty)
    {g : V → ℝ} (hg : Preserves g) (h : ∀ x ∈ L.feasible, 0 ≤ g x) :
    ∃ (c : ℝ) (u : I → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ u i) ∧
      ∀ x ∈ L.feasible, g x = c + ∑ i, u i * L.slack i x := by
  classical
  let s := univ.filter (fun i => ∃ x ∈ L.feasible, 0 < L.slack i x)
  let Z := {x | x ∈ L.equations ∧ ∀ i ∉ s, L.slack i x = 0}
  have sub : L.feasible ⊆ Z := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro i hi
    exact le_antisymm (le_of_not_gt (fun hp =>
      hi (mem_filter.mpr ⟨mem_univ _,x,hx,hp⟩))) (hx.2 i)
  have aff : AffineDomain Z := by
    intro x hx y hy a b hab
    refine ⟨L.domain x hx.1 y hy.1 a b hab, ?_⟩
    intro i hi
    rw [L.affine i x y a b hab, hx.2 i hi, hy.2 i hi, mul_zero, mul_zero, add_zero]
  have strict : ∀ i ∈ s, ∃ x ∈ Z, 0 < L.slack i x ∧ ∀ j ∈ s, 0 ≤ L.slack j x := by
    intro i hi
    obtain ⟨x,hx,hp⟩ := (mem_filter.mp hi).2
    exact ⟨x,sub hx,hp,fun j _ => hx.2 j⟩
  have valid : ∀ x ∈ Z, (∀ j ∈ s, 0 ≤ L.slack j x) → 0 ≤ g x := by
    intro x hx h'
    refine h x ⟨hx.1,?_⟩
    intro j
    by_cases hj : j ∈ s
    · exact h' j hj
    exact (hx.2 j hj).ge
  obtain ⟨c,u,hc,hu,he⟩ := decompose_strict aff (hne.mono sub) L.affine s strict hg valid
  refine ⟨c,u,hc,hu,?_⟩
  intro x hx
  rw [he x (sub hx)]
  exact congrArg (c + ·) (sum_subset (subset_univ s) fun j _ hj =>
    by rw [(sub hx).2 j hj, mul_zero])

end Formulation

end
end IntervalSums.Lower
