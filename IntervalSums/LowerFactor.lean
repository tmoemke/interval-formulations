/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerFarkas
public import IntervalSums.LowerBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Factoring the threshold matrix through an approximate formulation

The extended formulation adds two global inequalities and three per
count. The nonnegative factorization uses one more term for the
constant in the slack decomposition.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

variable {V I J X U W : Type} [Add V] [SMul ℝ V]

/-- A nonnegative factorization with one rank-one term per element of `I`. -/
structure Factors (I : Type) [Fintype I] (F : U → W → ℝ) where
  left : U → I → ℝ
  right : I → W → ℝ
  lpos : ∀ u i, 0 ≤ left u i
  rpos : ∀ i w, 0 ≤ right i w
  eval : ∀ u w, F u w = ∑ i, left u i * right i w

namespace Formulation

variable [Add X] [SMul ℝ X]

theorem factors [Fintype I] [Nonempty W] (L : Formulation V I X)
    (column : W → X) (f : U → X → ℝ) (hc : ∀ w, column w ∈ L.image)
    (hf : ∀ u, Preserves (f u)) (hv : ∀ u, ∀ x ∈ L.image, 0 ≤ f u x) :
    Nonempty (Factors (Option I) (fun u w => f u (column w))) := by
  choose z hz he using hc
  have hn : L.feasible.Nonempty := ⟨_, hz (Classical.arbitrary W)⟩
  have aff (u) : Preserves (fun x => f u (L.report x)) := by
    intro x y a b h
    dsimp only
    rw [L.proj _ _ a b h, hf u _ _ _ _ h]
  choose c g hc' hg h using fun u =>
    L.decompose hn (aff u) (fun x hx => hv u _ ⟨x,hx,rfl⟩)
  let left (u : U) : Option I → ℝ
    | none => c u
    | some i => g u i
  let right : Option I → W → ℝ
    | none => fun _ => 1
    | some i => fun w => L.slack i (z w)
  refine ⟨⟨left,right,?_,?_,?_⟩⟩
  · rintro u (_|i)
    · exact hc' u
    exact hg u i
  · rintro (_|i) w
    · exact zero_le_one
    exact (hz w).2 i
  · intro u w
    rw [Fintype.sum_option, ← he w]
    simp only [left, right, mul_one]
    exact h u _ (hz w)

abbrev Extra (V J : Type) := V × ℝ × (J → ℝ) × (J → ℝ)
abbrev Extended (I J : Type) := I ⊕ Bool ⊕ J ⊕ J ⊕ J

theorem extended_card (I J : Type) [Fintype I] [Fintype J] :
    Fintype.card (Extended I J) = Fintype.card I + 3 * Fintype.card J + 2 := by
  simp [Extended]
  omega

variable [Fintype J] (L : Formulation V I (X × (J → ℝ))) (R : ℕ) (B : ℝ)

/-- The extra coordinates are a threshold, excesses, and signed errors. -/
def extendSlack : Extended I J → Extra V J → ℝ
  | .inl i, z => L.slack i z.1
  | .inr (.inl false), z => z.2.1
  | .inr (.inl true), z => B - (R * z.2.1 + ∑ j, z.2.2.1 j)
  | .inr (.inr (.inl j)), z => z.2.2.1 j
  | .inr (.inr (.inr (.inl j))), z => z.2.1 + z.2.2.1 j - z.2.2.2 j
  | .inr (.inr (.inr (.inr j))), z => z.2.1 + z.2.2.1 j + z.2.2.2 j

def extended : Formulation (Extra V J) (Extended I J) (X × (J → ℝ)) where
  equations := {z | z.1 ∈ L.equations}
  domain := fun x hx y hy a b hab => L.domain x.1 hx y.1 hy a b hab
  slack := L.extendSlack R B
  affine := by
    have a : Preserves (fun z : Extra V J => z.2.1) := fun _ _ _ _ _ => rfl
    have r (j : J) : Preserves (fun z : Extra V J => z.2.2.1 j) := fun _ _ _ _ _ => rfl
    have y (j : J) : Preserves (fun z : Extra V J => z.2.2.2 j) := fun _ _ _ _ _ => rfl
    rintro (i|(_|_)|j|j|j)
    · exact fun x y a b h => L.affine i x.1 y.1 a b h
    · exact a
    · exact (Preserves.const B).sub ((a.mul R).add (Preserves.sum r))
    · exact r j
    · exact (a.add (r j)).sub (y j)
    · exact (a.add (r j)).add (y j)
  report := fun z => ((L.report z.1).1, (L.report z.1).2 + z.2.2.2)
  proj := by
    intro x y a b hab
    dsimp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    rw [L.proj _ _ a b hab]
    congr 1
    funext j
    simp
    ring

theorem extended_image : (L.extended R B).image = enlarge R B L.image := by
  ext ⟨x,C⟩
  constructor
  · rintro ⟨⟨v,a,r,y⟩,⟨he,h⟩,eq⟩
    change ((L.report v).1, (L.report v).2 + y) = (x,C) at eq
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    refine ⟨(L.report v).2, ⟨v,⟨he,fun i => h (.inl i)⟩,rfl⟩,?_⟩
    change Nonempty (Budget R B ((L.report v).2 + y - (L.report v).2))
    rw [add_sub_cancel_left]
    refine ⟨⟨a,r,h (.inr (.inl false)),fun j => h (.inr (.inr (.inl j))),?_,?_⟩⟩
    · intro j
      have hp : 0 ≤ a + r j - y j := h (.inr (.inr (.inr (.inl j))))
      have hn : 0 ≤ a + r j + y j := h (.inr (.inr (.inr (.inr j))))
      rw [abs_le]
      constructor <;> linarith
    exact sub_nonneg.mp (h (.inr (.inl true)))
  · rintro ⟨C',⟨v,⟨he,h⟩,eq⟩,⟨c⟩⟩
    change L.report v = (x,C') at eq
    refine ⟨(v,c.a,c.excess,C-C'),⟨he,?_⟩,?_⟩
    · rintro (i|(_|_)|j|j|j)
      · exact h i
      · exact c.apos
      · exact sub_nonneg.mpr c.cost
      · exact c.pos j
      · exact sub_nonneg.mpr (abs_le.mp (c.bound j)).2
      · exact neg_le_iff_add_nonneg'.mp (abs_le.mp (c.bound j)).1
    change ((L.report v).1, (L.report v).2 + (C-C')) = (x,C)
    simp [eq]

end Formulation

open Mixed

variable {m M A : ℕ} [Fintype I]

def matrix (E : System m M) (r : Test m A) (w : Fin m → Fin A) := quadratic E (bits r w)

abbrev Terms (m M A : ℕ) (I : Type) := Option (Formulation.Extended I (Count m M A))

theorem card_terms (m M A : ℕ) (I : Type) [Fintype I] :
    Fintype.card (Terms m M A I) = Fintype.card I + 3 * Fintype.card (Count m M A) + 3 := by
  unfold Terms
  rw [Fintype.card_option, Formulation.extended_card]

theorem factor_of_enlargement {E : System m M} (hE : Sound E) (hA : 0 < A) (hm : m ≤ 36*M)
    (L : Formulation V I (Point m M A)) {B : ℝ} (hb : 288 * B ≤ 1 / 8)
    (hin : hull E A ⊆ enlarge (m + 6*M) B L.image)
    (hout : L.image ⊆ enlarge (m + 6*M) B (hull E A)) :
    Nonempty (Factors (Terms m M A I) (matrix (A := A) E)) := by
  letI : Nonempty (Fin A) := ⟨⟨0,hA⟩⟩
  let L' := L.extended (m + 6*M) B
  let col (w : Fin m → Fin A) := (canonical w, answers E (canonical w))
  let f (r : Test m A) (z : Point m M A) := row E r z.1 z.2
  have hc (w) : col w ∈ L'.image := by
    rw [Formulation.extended_image]
    exact hin (canonical_mem E w)
  have hv (r) (z) (hz : z ∈ L'.image) : 0 ≤ f r z := by
    rw [Formulation.extended_image] at hz
    refine le_trans ?_ (double_transfer hE hA hm hout r hz)
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) M)]
  have he : matrix E = (fun r w => f r (col w)) := by
    funext r w
    exact (canonical_row E r w).symm
  rw [he]
  exact L'.factors col f hc (row_affine E) hv

/-- A lift with `s` inequalities gives a nonnegative factorization with
`s + 3D + 3` terms, for every normalized exponent, including infinity. -/
theorem factor_of_approx [Nonempty (Count m M A)] {E : System m M} (hE : Sound E)
    (hA : 2 ≤ A) (hm : m ≤ 36*M) (hp : 0 < m + 6*M)
    (L : Formulation V I (Point m M A)) {ε : ℝ} {p : Exponent}
    (hb : 288 * allowance (Fintype.card (Count m M A)) (m + 6*M) p ε ≤ 1 / 8)
    (ha : Approx id (uniform (Count m M A)) p ε (hull E A) L.image) :
    Nonempty (Factors (Terms m M A I) (matrix (A := A) E)) := by
  let r : Test m A := fun _ => ⟨0, by omega⟩
  have hR : m + 6*M ≤ Fintype.card (Count m M A) := by
    rw [← card_support]
    exact Fintype.card_le_of_injective _ (pick_injective E r)
  exact factor_of_enlargement hE (by omega) hm L hb
    (covers_subset p hp hR ha.1) (covers_subset p hp hR ha.2)

end
end IntervalSums.Lower
