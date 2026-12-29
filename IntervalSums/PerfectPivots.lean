/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandPaths
public import IntervalSums.SparseSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Perfect pivot trees for dyadic resolutions

At height a the perfect tree has one pivot for each interior cut of
the resolution 2^a. Preorder names correspond bijectively to mark ranks.
Keeping every mark and enumerating them in order recovers these ranks.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Search Requests
noncomputable section

/-- Only the tree shape is used. The actual tests are supplied by the search. -/
def perfect : ℕ → Requests
  | 0 => .empty
  | a+1 => .pivot (fun _ => false) (perfect a) (perfect a)

theorem perfect_height (a : ℕ) : (perfect a).height = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [perfect,Requests.height,ih]

theorem perfect_size (a : ℕ) : (perfect a).size = 2^a - 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [perfect,size,ih,pow_succ]
    have := Nat.one_le_two_pow (n := a)
    omega

/-- Send a preorder name to its zero-based rank among the interior cuts. -/
def rankEquiv (x : Requests) : Fin x.size ≃ Fin x.size :=
  let f (i : Fin x.size) : Fin x.size :=
    ⟨x.orderAt 0 i, x.orderAt_lt (Nat.zero_le _) (by simp)⟩
  have inj : Function.Injective f := fun i j h =>
    Fin.ext (Cells.index_injective x (Nat.zero_le i.val) (by simp)
      (Nat.zero_le j.val) (by simp) (congrArg Fin.val h))
  Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem rankEquiv_apply (x : Requests) (i : Fin x.size) :
    (rankEquiv x i).val = x.orderAt 0 i := rfl

theorem kept_univ (x : Requests) : x.kept univ = univ :=
  Subset.antisymm (subset_univ _) (x.subset_kept _)

theorem inOrder_univ (x : Requests) (i : Fin (x.kept univ).card) :
    x.orderAt 0 (inOrder (x := x) univ i).val = i.val := by
  have hc : (range x.size).card = (x.kept univ).card := by simp [kept_univ]
  have h := orderEmbOfFin_unique hc (fun j => mem_range.mpr
    (rankEquiv x (inOrder (x := x) univ j).val).isLt) (inOrder_strict (x := x) univ)
  have he := orderEmbOfFin_unique hc (f := Fin.val)
    (fun j => mem_range.mpr (j.isLt.trans_eq (hc.symm.trans (card_range _)))) (fun _ _ h => h)
  exact congrFun (h.trans he.symm) i

theorem perfect_scale {a : ℕ} (B : Upper.Allocation a) (hs : 0 < B.selected) :
    Scale (perfect a) (perfect a).size a B.excess B.selected where
  height := (perfect_height a).le
  span := by rw [perfect_size]; exact Nat.sub_le _ _
  pos := hs
  enough := (ratio_index hs B.within).1

end
end IntervalSums.Comparison.Pivot.Band
