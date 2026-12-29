/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandDescriptors
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Paths of the retained marks, in mark order

The indices of requests are in traversal order. Sorting by the mark index
before recording paths makes every restriction a sublist, even when the
same path occurs at several marks.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Search Requests
noncomputable section

variable {x : Requests} {Z : Type} {K J : Finset (Fin x.size)}

private def markOrder (K : Finset (Fin x.size)) : LinearOrder ↥(x.kept K) :=
  LinearOrder.lift' (fun i : x.kept K => x.orderAt 0 i.val) fun i j he =>
    Subtype.ext (Fin.ext (Cells.index_injective x (Nat.zero_le i.val.val) (by simp)
      (Nat.zero_le j.val.val) (by simp) he))

def inOrder (K : Finset (Fin x.size)) : Fin (x.kept K).card ≃ ↥(x.kept K) :=
  letI := markOrder K
  (Fintype.orderIsoFinOfCardEq ↥(x.kept K) (Fintype.card_coe _)).toEquiv

theorem inOrder_strict (K : Finset (Fin x.size)) :
    StrictMono (fun j => x.orderAt 0 (inOrder K j).val) := by
  intro i j h
  letI := markOrder K
  exact @OrderIso.strictMono (Fin (x.kept K).card) ↥(x.kept K) _
    (markOrder K).toPartialOrder.toPreorder
    (Fintype.orderIsoFinOfCardEq ↥(x.kept K) (Fintype.card_coe _)) i j h

/-- The sublist embedding sends each retained mark to its rank in the larger set. -/
def rankEmbedding (sub : K ⊆ J) : Fin (x.kept K).card ↪o Fin (x.kept J).card :=
  OrderEmbedding.ofStrictMono
    (fun i => (inOrder J).symm ⟨(inOrder K i).val,x.kept_mono sub (inOrder K i).property⟩)
    (by
      intro i j h
      apply (inOrder_strict J).lt_iff_lt.mp
      simp only [Equiv.apply_symm_apply]
      exact inOrder_strict K h)

theorem inOrder_rankEmbedding (sub : K ⊆ J) (i : Fin (x.kept K).card) :
    inOrder J (rankEmbedding sub i) =
      ⟨(inOrder K i).val,x.kept_mono sub (inOrder K i).property⟩ :=
  (inOrder J).apply_symm_apply _

def pathsOf (path : Z → List Bool) (K : Finset (Fin x.size)) (v : x.kept K → Z) :=
  List.ofFn (fun j => path (v (inOrder K j)))

private theorem ofFn_sublist {A : Type} {m n : ℕ} (f : Fin m → A) (g : Fin n → A)
    (e : Fin m ↪o Fin n) (he : ∀ i, f i = g (e i)) :
    (List.ofFn f).Sublist (List.ofFn g) := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let left : Fin (List.ofFn f).length ≃o Fin m := Fin.castOrderIso List.length_ofFn
  let right : Fin (List.ofFn g).length ≃o Fin n := Fin.castOrderIso List.length_ofFn
  refine ⟨(left.toOrderEmbedding.trans e).trans right.symm.toOrderEmbedding,?_⟩
  intro i
  rw [List.get_ofFn,List.get_ofFn]
  exact he (left i)

theorem paths_sublist (path : Z → List Bool) {K J : Finset (Fin x.size)}
    (sub : K ⊆ J) (v : x.kept J → Z) :
    (pathsOf path K (Cells.restrictNames sub v)).Sublist (pathsOf path J v) := by
  apply ofFn_sublist _ _ (rankEmbedding sub)
  intro i
  rw [inOrder_rankEmbedding]
  rfl

end
end IntervalSums.Comparison.Pivot.Band
