/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerRows
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transferring row inequalities through an approximate formulation

The error certificate has a common threshold and one nonnegative excess
per coordinate. It bounds the sum of absolute errors on any support of
the prescribed size. Only the counts may change in a transfer.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

variable {V : Type} [Add V] [SMul ℝ V]

def Preserves (f : V → ℝ) : Prop :=
  ∀ (x y : V) (a b : ℝ), a+b = 1 → f (a • x + b • y) = a * f x + b * f y

namespace Preserves

variable {f g : V → ℝ}

theorem const (c : ℝ) : Preserves (V := V) (fun _ => c) := by
  intro x y a b h
  rw [← add_mul, h, one_mul]

theorem add (hf : Preserves f) (hg : Preserves g) : Preserves (fun x => f x + g x) := by
  intro x y a b h
  dsimp only
  rw [hf x y a b h, hg x y a b h]
  ring

theorem sub (hf : Preserves f) (hg : Preserves g) : Preserves (fun x => f x - g x) := by
  intro x y a b h
  dsimp only
  rw [hf x y a b h, hg x y a b h]
  ring

theorem mul (c : ℝ) (hf : Preserves f) : Preserves (fun x => c * f x) := by
  intro x y a b h
  dsimp only
  rw [hf x y a b h]
  ring

theorem sum {J : Type} [Fintype J] {F : J → V → ℝ} (hF : ∀ j, Preserves (F j)) :
    Preserves (fun x => ∑ j, F j x) := by
  intro x y a b h
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => hF j x y a b h

end Preserves

variable {m M A : ℕ}

abbrev Point (m M A : ℕ) := ArrayWord m A × (Count m M A → ℝ)

def hull (E : System m M) (A : ℕ) : Set (Point m M A) :=
  convexHull ℝ {z | Binary z.1 ∧ z.2 = answers E z.1}

theorem canonical_mem (E : System m M) (w : Fin m → Fin A) :
    (canonical w, answers E (canonical w)) ∈ hull E A :=
  subset_convexHull ℝ _ ⟨canonical_binary w, rfl⟩

theorem row_affine (E : System m M) (r : Test m A) :
    Preserves (fun z : Point m M A => row E r z.1 z.2) := by
  have coord (i : Fin m) (a : Fin A) : Preserves (fun z : Point m M A => z.1 i a) :=
    fun _ _ _ _ _ => rfl
  have count (j : Count m M A) : Preserves (fun z : Point m M A => z.2 j) :=
    fun _ _ _ _ _ => rfl
  have pre (i : Fin m) : Preserves (fun z : Point m M A => pref z.1 i (r i)) := by
    unfold pref
    apply Preserves.sum
    intro a
    by_cases h : a.val ≤ (r i).val
    · simp only [if_pos h]; exact coord i a
    simp only [if_neg h]; exact Preserves.const _
  have terms (e : Fin M) : Preserves (fun z : Point m M A => expanded E r z.1 z.2 e) := by
    unfold expanded Eqn.linearPart
    refine Preserves.add (Preserves.add (Preserves.add (Preserves.const _)
      (Preserves.mul _ (((pre _).add (pre _)).add (pre _)))) (Preserves.mul _ (pre _))) ?_
    apply Preserves.sum
    intro p
    exact Preserves.mul _ (((Preserves.mul _ (count _)).sub (Preserves.const _)).add (pre _))
  unfold row
  refine Preserves.add ((Preserves.sum terms).sub (Preserves.const _)) (Preserves.mul _ ?_)
  apply Preserves.sum
  intro i
  exact ((Preserves.const _).add (Preserves.sum (coord i))).sub (Preserves.mul _ (count _))

theorem hull_lower {E : System m M} (hE : Sound E) (hA : 0 < A) (r : Test m A)
    {z : Point m M A} (hz : z ∈ hull E A) : (M:ℝ)/8 ≤ row E r z.1 z.2 := by
  let S : Set (Point m M A) := {u | (M:ℝ)/8 ≤ row E r u.1 u.2}
  have conv : Convex ℝ S := by
    intro x hx y hy a b ha hb h
    change (M:ℝ)/8 ≤ row E r (a • x + b • y).1 (a • x + b • y).2
    have he := row_affine E r x y a b h
    dsimp only at he
    rw [he]
    exact (show (M:ℝ)/8 = a * (M/8) + b * (M/8) by rw [← add_mul, h, one_mul]).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
  exact convexHull_min (t := S) (by
    rintro ⟨x,C⟩ ⟨hx, hC⟩
    change C = answers E x at hC
    subst C
    exact row_lower hE r hA hx) conv hz

variable {J : Type} [Fintype J] {R : ℕ} {B : ℝ}

/-- The linear inequalities for a top-\(R\) error budget. -/
structure Budget (R : ℕ) (B : ℝ) (y : J → ℝ) where
  a : ℝ
  excess : J → ℝ
  apos : 0 ≤ a
  pos : ∀ j, 0 ≤ excess j
  bound : ∀ j, |y j| ≤ a + excess j
  cost : R * a + ∑ j, excess j ≤ B

theorem Budget.on_support {y : J → ℝ} (c : Budget R B y) {U : Type} [Fintype U]
    (f : U → J) (hf : Function.Injective f) (hR : Fintype.card U = R) :
    ∑ i, |y (f i)| ≤ B := by
  classical
  apply (sum_le_sum (s := univ) (fun i _ => c.bound (f i))).trans
  rw [sum_add_distrib, sum_const, card_univ, hR, nsmul_eq_mul, ← sum_image hf.injOn]
  exact (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => c.pos j))).trans c.cost

def enlarge {X : Type} (R : ℕ) (B : ℝ) (K : Set (X × (J → ℝ))) : Set (X × (J → ℝ)) :=
  {z | ∃ C, (z.1,C) ∈ K ∧ Nonempty (Budget R B (z.2 - C))}

theorem transfer (E : System m M) (r : Test m A) (hm : m ≤ 36*M)
    {K : Set (Point m M A)} {L : ℝ} (h : ∀ z ∈ K, L ≤ row E r z.1 z.2)
    {z : Point m M A} (hz : z ∈ enlarge (m + 6*M) B K) :
    L - 144 * M * B ≤ row E r z.1 z.2 := by
  obtain ⟨C, hC, ⟨c⟩⟩ := hz
  have hb := c.on_support (pick E r) (pick_injective E r) (card_support m M)
  have he := (row_dist E hm r z.1 z.2 C).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have hl : L ≤ row E r z.1 C := h _ hC
  linarith [(abs_le.mp he).1]

theorem double_transfer {E : System m M} (hE : Sound E) (hA : 0 < A) (hm : m ≤ 36*M)
    {K : Set (Point m M A)} (hK : K ⊆ enlarge (m + 6*M) B (hull E A))
    (r : Test m A) {z : Point m M A} (hz : z ∈ enlarge (m + 6*M) B K) :
    (M:ℝ)/8 - 288 * M * B ≤ row E r z.1 z.2 := by
  have h (u) (hu : u ∈ K) := transfer E r hm (fun _ ht => hull_lower hE hA r ht) (hK hu)
  have he := transfer E r hm h hz
  linarith

end
end IntervalSums.Lower
