/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingMassart
public import Mathlib.Data.Sym.Card

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting monotone continuations by their multiplicities

An evaluation may depend on the entire record as well as the ordered
label. Only the label can depend on the continuation. We compare sublevel
sets directly, so repeated positions need no sorting convention.
-/
namespace IntervalSums.Flow.Sample
open Finset
noncomputable section
open Classical

variable {X G I P : Type} [Fintype I] [LinearOrder P] {M : ℕ}

def histogram (f : I → Fin M) : Sym (Fin M) (Fintype.card I) :=
  ⟨univ.val.map f, by simp⟩

theorem histogram_le {pos : I → P} {f g : I → Fin M}
    (hf : ∀ i j, pos i ≤ pos j → f i ≤ f j)
    (hg : ∀ i j, pos i ≤ pos j → g i ≤ g j)
    (he : histogram f = histogram g) (i : I) : f i ≤ g i := by
  by_contra! h
  let t (a : I → Fin M) := univ.filter (fun j => a j ≤ g i)
  have hc : (t f).card = (t g).card := by
    have H := congrArg (fun s : Sym (Fin M) (Fintype.card I) =>
      (s.val.filter (fun b => b ≤ g i)).card) he
    simp only [histogram, Multiset.filter_map, Multiset.card_map] at H
    exact H
  have ht : t f ⊂ t g := by
    constructor
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      have H : pos j ≤ pos i := le_of_not_gt fun h' => h.not_ge ((hf i j h'.le).trans hj')
      exact mem_filter.mpr ⟨mem_univ _,hg j i H⟩
    · intro H
      exact h.not_ge (mem_filter.mp (H (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
  exact (card_lt_card ht).ne hc

theorem histogram_unique {pos : I → P} {f g : I → Fin M}
    (hf : ∀ i j, pos i ≤ pos j → f i ≤ f j)
    (hg : ∀ i j, pos i ≤ pos j → g i ≤ g j)
    (he : histogram f = histogram g) : f = g :=
  funext fun i => le_antisymm (histogram_le hf hg he i) (histogram_le hg hf he.symm i)

theorem monotone_vectors [Fintype G] {F : G → X → ℝ} (hM : 0 < M)
    (pos : X → P) (label : G → X → Fin M)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g h x, label g x = label h x → F g x = F h x)
    (z : I → X) :
    (vectors F z).card ≤ (Fintype.card I + M - 1).choose (M-1) := by
  have hrep (v : ↥(vectors F z)) : ∃ g, (fun i => F g (z i)) = v.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp v.property
    exact ⟨g,hg⟩
  choose rep hr using hrep
  let code := fun v : ↥(vectors F z) => histogram (fun i => label (rep v) (z i))
  have hi : Function.Injective code := by
    intro v w h
    have he := histogram_unique (pos := pos ∘ z)
      (fun i j => hmono (rep v) (z i) (z j)) (fun i j => hmono (rep w) (z i) (z j)) h
    apply Subtype.ext
    rw [← hr, ← hr]
    exact funext fun i => heval _ _ _ (congrFun he i)
  have hc := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin, add_comm] at hc
  rw [← Nat.choose_symm (show M - 1 ≤ Fintype.card I + M - 1 by omega),
    show Fintype.card I + M - 1 - (M-1) = Fintype.card I by omega]
  exact hc

theorem monotone_complexity [Fintype G] [DecidableEq I] [Nonempty I]
    {F : G → X → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ g x, |F g x| ≤ A)
    (hM : 0 < M) (pos : X → P) (label : G → X → Fin M)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g h x, label g x = label h x → F g x = F h x) :
    Complexity F I (A * Real.sqrt (2 * Real.log
      (2 * ((Fintype.card I + M - 1).choose (M-1) : ℝ)) / Fintype.card I)) :=
  massart_complexity hA hF (monotone_vectors hM pos label hmono heval)

end
end IntervalSums.Flow.Sample
