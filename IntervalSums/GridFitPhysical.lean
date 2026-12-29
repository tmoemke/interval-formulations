/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFitProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading grid slots and verification observations from physical rows

The number of marks reserved for an earlier observation is subtracted
before the list budget is checked. An observation-only occurrence can
therefore use its entire budget for verification. A separate occurrence
can use the same truthful answers at the same seed for a grid.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {a q t l P k : ℕ} {Ω : Type} (B : Allocation a) (H : PhysicalHeader)
    {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P k) a H.d H.f (perfect a).size (g ω) H.c)
    (hz : ∀ ω, Monotone (z ω))
    (seed : Seed (U P k) (pos_U P k))
    (hb : 0 < B.selected) {J : Finset (Fin (perfect a).size)}
    (E : Observation J B.selected B.excess (U P k)
      ((header a (D P k) H.d H.f H.c).Data a (x := perfect a)))
    (hj : J.card ≤ B.selected) {R : Type} [Fintype R] (α u : R → ℝ)

abbrev PhysicalInput :=
  Input (active B H W hz seed hb E hj α u).R.ord (active B H W hz seed hb E hj α u).R.allows

def observed : PhysicalInput B H W hz seed hb E hj α u :=
  Input.empty (show (∅ : Finset (Fin (perfect a).size)).card ≤ B.selected - J.card from
    by simp)

def physicalLists (G : Grid a q l) (cut : Lists q t l → ℝ)
    (hs : J.card + min (q / 2^l) (capacity q t l) ≤ B.selected) :
    PhysicalInput B H W hz seed hb E hj α u :=
  Input.grid G cut (lists_card q t l).le (show min (q / 2^l) (capacity q t l) ≤
    B.selected - J.card from by omega)

def keepAll : Observation (∅ : Finset (Fin (perfect a).size)) B.selected B.excess (U P k)
    ((header a (D P k) H.d H.f H.c).Data a (x := perfect a)) :=
  ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun _ _ _ _ => rfl⟩

def gridLists (G : Grid a q l) (cut : Lists q t l → ℝ)
    (hs : B.selected = min (q / 2^l) (capacity q t l)) :
    PhysicalInput B H W hz seed hb (keepAll (P := P) (k := k) B H) (by simp) α u :=
  physicalLists B H W hz seed hb (keepAll B H) (by simp) α u G cut (by simp [hs])

theorem grid_weight (ω : Ω) :
    (active B H W hz seed hb (keepAll B H) (by simp) α u).weight ω = 1 := rfl

/-- Two occurrences with the same cut read identical labels, including
a copied slot and the slot at its child. -/
theorem copy {I : Type} (G : Grid a q l) (cut : I → ℝ) (x : Fin (perfect a).size → ℝ)
    (i j : I) (he : cut i = cut j) :
    (G.tests cut).labelOf x i = (G.tests cut).labelOf x j := by
  have hh : (G.tests cut).hits x i = (G.tests cut).hits x j := by
    ext y
    simp only [Multi.Thresholds.hits,mem_filter,Multi.Thresholds.value,
      Multi.Thresholds.read,Grid.tests,he]
  apply Fin.ext
  simp only [Multi.Thresholds.labelOf]
  apply congrArg Fin.val
  exact (show ∀ {s t : Finset (Fin (q / 2^l + 1))}, s = t → ∀ hs ht, s.max' hs = t.max' ht
    from fun {_ _} h => by cases h; intros; rfl) hh _ _

end
end IntervalSums.Upper.NamedKey.GridFit
