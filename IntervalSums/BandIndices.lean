/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandDescriptors
public import IntervalSums.ListCode
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coding the original request among retained pivots

Store the requested preorder indices in increasing order and pad to
the number of retained pivots with the unused index `x.size`. The
number of requested indices need not be transmitted separately.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Search Requests
noncomputable section

variable {x : Requests} (a : ℕ) (hx : x.size < 2^a)

def indexCode (K : Finset (Fin x.size)) : ListCode.Lists (x.kept K).card (2^a) :=
  let e := K.orderEmbOfFin rfl
  ⟨fun i => if h : i.val < K.card then
      ⟨(e ⟨i.val,h⟩).val,(e _).isLt.trans hx⟩
    else ⟨x.size,hx⟩,by
    intro i j hij
    have h := Fin.le_def.mp hij
    apply Fin.le_def.mpr
    dsimp only
    split_ifs with hi hj hj
    · exact e.monotone (Fin.le_def.mpr h)
    · exact (e _).isLt.le
    · omega
    · exact le_rfl⟩

theorem index_mem (K : Finset (Fin x.size)) (p : Fin x.size) :
    p ∈ K ↔ ∃ i, ((indexCode a hx K).val i).val = p.val := by
  constructor
  · intro hp
    have hr : p ∈ Set.range (K.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hp
    obtain ⟨i,hi⟩ := hr
    refine ⟨⟨i.val,i.isLt.trans_le (card_le_card (x.subset_kept K))⟩,?_⟩
    simp only [indexCode,dif_pos i.isLt]
    exact congrArg Fin.val hi
  · rintro ⟨i,hi⟩
    simp only [indexCode] at hi
    split at hi
    · rename_i h
      have he : K.orderEmbOfFin rfl ⟨i.val,h⟩ = p := Fin.ext hi
      rw [← he]
      exact orderEmbOfFin_mem _ _ _
    · exact (p.isLt.ne hi.symm).elim

private theorem occurs_iff {m n C : ℕ} {u : ListCode.Lists m C} {v : ListCode.Lists n C}
    (hc : m = n) (he : HEq u v) (p : ℕ) :
    (∃ i, (u.val i).val = p) ↔ ∃ j, (v.val j).val = p := by
  subst n
  rw [eq_of_heq he]

theorem indexCode_inj {K J : Finset (Fin x.size)}
    (hc : (x.kept K).card = (x.kept J).card)
    (he : HEq (indexCode a hx K) (indexCode a hx J)) : K = J := by
  ext p
  rw [index_mem a hx K,index_mem a hx J]
  exact occurs_iff hc he p.val

end
end IntervalSums.Comparison.Pivot.Band
