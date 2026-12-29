/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalRetained
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Indexing a packed forest by the retained mark order

Each path has a rank among the retained pivots. That rank is
computed by counting smaller marks, so no inverse of a classical
permutation is used by the decoder.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Search Comparison.Pivot.Band
variable {x : Requests} (K : Finset (Fin x.size))

def ordinal (i : x.kept K) : ℕ :=
  ((retained x K).filter (fun j : Fin x.size => x.orderAt 0 j < x.orderAt 0 i.val)).card

theorem ordinal_eq (j : Fin (x.kept K).card) :
    ordinal K (inOrder K j) = j.val := by
  rw [ordinal,retained_eq,← Fin.card_Iio j]
  symm
  apply card_bij (fun i _ => (inOrder K i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(inOrder K i).property,inOrder_strict K (mem_Iio.mp hi)⟩
  · intro i _ h _ he
    exact (inOrder K).injective (Subtype.ext he)
  intro i hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  let k := (inOrder K).symm ⟨i,hi⟩
  have he : inOrder K k = ⟨i,hi⟩ := (inOrder K).apply_symm_apply _
  refine ⟨k,mem_Iio.mpr ((inOrder_strict K).lt_iff_lt.mp ?_),congrArg Subtype.val he⟩
  simpa only [he] using hl

theorem ordinal_lt (i : x.kept K) : ordinal K i < (x.kept K).card := by
  obtain ⟨j,rfl⟩ := (inOrder K).surjective i
  rw [ordinal_eq]
  exact j.isLt

def matchesList (p : List (List Bool)) (g : x.kept K → List Bool) :=
  ∀ i, p[ordinal K i]? = some (g i)

instance (p : List (List Bool)) (g : x.kept K → List Bool) :
    Decidable (matchesList K p g) := by
  letI := keptFintype x K
  unfold matchesList
  infer_instance

theorem matches_iff {Z : Type} (a : Z → List Bool) (g : x.kept K → Z)
    {p : List (List Bool)} (hp : p.length = (x.kept K).card) :
    matchesList K p (fun i => a (g i)) ↔ p = pathsOf a K g := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [pathsOf,hp]
    intro i hi hj
    let j : Fin (x.kept K).card := ⟨i,hi.trans_eq hp⟩
    have he := h (inOrder K j)
    rw [ordinal_eq,List.getElem?_eq_getElem (by exact hi)] at he
    simp only [pathsOf,List.getElem_ofFn]
    exact Option.some.inj he
  intro he i
  obtain ⟨j,rfl⟩ := (inOrder K).surjective i
  rw [he,ordinal_eq,pathsOf,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
