/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.WellFounded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Allocating a shared walk budget

Place one delimiter after each pivot's walks and pad on the right.
The set of delimiter positions determines all lengths, including zero
lengths. The code uses one bit per pivot and one per available walk.
-/
namespace IntervalSums.Unary
open Finset

def shapes (P R : ℕ) : Finset (Fin P → ℕ) :=
  ((univ : Finset (Fin P → Fin (R+1))).image (fun l i => (l i).val)).filter
    (fun l => ∑ i, l i ≤ R)

variable {P R : ℕ}

theorem mem_shapes {l : Fin P → ℕ} : l ∈ shapes P R ↔ ∑ i, l i ≤ R := by
  rw [shapes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hi (i : Fin P) : l i ≤ R :=
    (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  exact mem_image.mpr ⟨fun i => ⟨l i, Nat.lt_succ_of_le (hi i)⟩, mem_univ _, rfl⟩

private def upto (i : Fin P) := univ.filter (fun j => j ≤ i)

private def delimiter (l : ↥(shapes P R)) (i : Fin P) : Fin (P + R) :=
  ⟨i.val + ∑ j ∈ upto i, l.val j,
   Nat.add_lt_add_of_lt_of_le i.isLt
     ((sum_le_sum_of_subset (subset_univ _)).trans (mem_shapes.mp l.property))⟩

private theorem delimiter_strict (l : ↥(shapes P R)) : StrictMono (delimiter l) := by
  intro i j hij
  refine Nat.add_lt_add_of_lt_of_le hij (sum_le_sum_of_subset ?_)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans hij.le⟩

private theorem injective :
    Function.Injective (fun l : ↥(shapes P R) => Set.range (delimiter l)) := by
  intro l m h
  have he := ((delimiter_strict l).range_inj (delimiter_strict m)).mp h
  apply Subtype.ext
  funext i
  refine wellFounded_lt.induction (C := fun j => l.val j = m.val j) i ?_
  · intro i ih
    have hp : (∑ j ∈ upto i, l.val j) = ∑ j ∈ upto i, m.val j :=
      Nat.add_left_cancel (congrArg Fin.val (congrFun he i))
    have hi : i ∈ upto i := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    rw [← sum_erase_add _ _ hi, ← sum_erase_add (upto i) m.val hi] at hp
    have hs : (∑ j ∈ (upto i).erase i, l.val j) = ∑ j ∈ (upto i).erase i, m.val j := by
      refine sum_congr rfl fun j hj => ih j ?_
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (mem_filter.mp hj').2 hne
    rw [hs] at hp
    exact Nat.add_left_cancel hp

theorem shapes_card (P R : ℕ) : (shapes P R).card ≤ 2 ^ (P + R) := by
  simpa only [Fintype.card_coe, Fintype.card_set, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (injective (P := P) (R := R))

end IntervalSums.Unary
